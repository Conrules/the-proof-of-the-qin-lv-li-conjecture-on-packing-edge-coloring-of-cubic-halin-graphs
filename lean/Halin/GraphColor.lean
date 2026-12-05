import Halin.Graph
import Halin.PinUniqueness
import Halin.Packing

/-!
Transfer a socket coloring to ordinary graph edges. Each edge is
represented by any one joined pair. The result is independent of how we
choose the representation for the purposes of packing.
-/

namespace Halin.Wiring

variable {V : Type*} {A : Wiring V}

structure EdgePins (e : A.graph.edgeSet) where
  left : Pin V
  right : Pin V
  wired : A.Mates left right
  edge : e.val = s(left.1,right.1)

theorem existsEdgePins (e : A.graph.edgeSet) : Nonempty (EdgePins e) := by
  obtain ⟨⟨u,v⟩,he⟩ := e
  have g := (SimpleGraph.mem_edgeSet (G := A.graph)).mp he
  obtain ⟨_,a,b,hab⟩ := graph_adj.mp g
  exact ⟨⟨(u,a),(v,b),hab,rfl⟩⟩

noncomputable def edgePins (e : A.graph.edgeSet) : EdgePins e :=
  Classical.choice (existsEdgePins e)

noncomputable def edgeColor (f : Pin V → Color) (e : A.graph.edgeSet) : Color :=
  f (edgePins e).left

theorem edgeColor_incident {f : Pin V → Color} (good : A.ColorOK f)
    {e : A.graph.edgeSet} {u : V} (hu : u ∈ e.val) :
    ∃ v : V, ∃ a b : Slot, e.val = s(u,v) ∧
      A.Mates (u,a) (v,b) ∧ f (u,a) = edgeColor f e := by
  let w := edgePins e
  rw [w.edge, Sym2.mem_iff] at hu
  rcases hu with h | h
  · refine ⟨w.right.1,w.left.2,w.right.2,?_,?_,?_⟩
    · exact w.edge.trans (congrArg (fun z => s(z,w.right.1)) h.symm)
    · exact h.symm ▸ w.wired
    · exact congrArg (fun v => f (v,w.left.2)) h
  · have c := (good.glue w.wired).1.symm
    refine ⟨w.left.1,w.right.2,w.left.2,?_,?_,?_⟩
    · exact w.edge.trans (Sym2.eq_swap.trans (congrArg (fun z => s(z,w.left.1)) h.symm))
    · exact h.symm ▸ w.wired.symm
    · exact (congrArg (fun v => f (v,w.right.2)) h).trans c

theorem same_color_disjoint {f : Pin V → Color} (good : A.ColorOK f) (one : A.Exclusive)
    {e h : A.graph.edgeSet} (ne : e ≠ h) (same : edgeColor f e = edgeColor f h)
    {u : V} (he : u ∈ e.val) (hh : u ∈ h.val) : False := by
  obtain ⟨x,a,b,xe,ea,ec⟩ := edgeColor_incident good he
  obtain ⟨y,c,d,yh,ha,hc⟩ := edgeColor_incident good hh
  have eq := good.1 u (ec.trans (same.trans hc.symm))
  subst c
  have ends := congrArg Prod.fst (one _ _ _ ea ha)
  exact ne (Subtype.ext (xe.trans ((congrArg (fun z => s(u,z)) ends).trans yh.symm)))

theorem strong_color_no_link {f : Pin V → Color} (good : A.ColorOK f) (one : A.Exclusive)
    {e h : A.graph.edgeSet} (ne : e ≠ h) (same : edgeColor f e = edgeColor f h)
    (positive : edgeColor f e ≠ 0) {u v : V} (he : u ∈ e.val) (hh : v ∈ h.val)
    (uv : A.graph.Adj u v) : False := by
  obtain ⟨_,i,j,wire⟩ := graph_adj.mp uv
  obtain ⟨x,a,b,xe,ea,ec⟩ := edgeColor_incident good he
  obtain ⟨y,c,d,yh,ha,hc⟩ := edgeColor_incident good hh
  have notOwn : edgeColor f e ≠ f (u,i) := by
    intro own
    have eq := good.1 u (ec.trans own)
    subst a
    have eqv : x = v := congrArg Prod.fst (one _ _ _ ea wire)
    apply same_color_disjoint good one ne same (u := v) _ hh
    rw [xe, eqv]
    exact Sym2.mem_mk_right _ _
  have at_u : (coloringPort f (u,i)).Has (edgeColor f e) :=
    (Port.has_ofColors_iff _ _ _).mpr ⟨a,ec⟩
  have at_v : (coloringPort f (v,j)).Has (edgeColor f e) :=
    (Port.has_ofColors_iff _ _ _).mpr ⟨c,hc.trans same.symm⟩
  exact (good.glue wire).2 _ positive notOwn at_u at_v

theorem ColorOK.packing {f : Pin V → Color} (good : A.ColorOK f) (one : A.Exclusive) :
    Packing A.graph := by
  apply (packing_iff_local _).mpr
  refine ⟨edgeColor f, fun _ _ ne same => ⟨?_, ?_⟩⟩
  · intro u he hf
    exact same_color_disjoint good one ne same he hf
  · intro positive u v he hf uv
    exact strong_color_no_link good one ne same positive he hf uv

end Halin.Wiring
