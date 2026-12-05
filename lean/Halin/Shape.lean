import Halin.Graph

namespace Halin

namespace Branch

theorem eq_leaf_of_leaves_one {T : Branch} (h : T.leaves = 1) : T = .leaf := by
  cases T with
  | leaf => rfl
  | fork l r =>
    have hp := l.leaves_pos
    have hq := r.leaves_pos
    change l.leaves + r.leaves = 1 at h
    omega

theorem eq_fork_leaves_of_leaves_two {T : Branch} (h : T.leaves = 2) :
    T = .fork .leaf .leaf := by
  cases T with
  | leaf => exact (by decide : (1 : Nat) ≠ 2) h |>.elim
  | fork l r =>
    have hp := l.leaves_pos
    have hq := r.leaves_pos
    change l.leaves + r.leaves = 2 at h
    rw [eq_leaf_of_leaves_one (show l.leaves = 1 by omega),
      eq_leaf_of_leaves_one (show r.leaves = 1 by omega)]

end Branch

namespace PlaneTree

abbrev halinGraph (T : PlaneTree) : SimpleGraph T.V := T.wires.graph

def prismShape : PlaneTree := cherry (.fork .leaf .leaf)

private theorem rotate_left_inv (T : PlaneTree) (v : T.V) :
    (rotateMap T.rotate.rotate).vertex ((rotateMap T.rotate).vertex ((rotateMap T).vertex v)) = v := by
  rcases v with ⟨⟩ | _ | _ | _ <;> rfl

def rotateIso (T : PlaneTree) : T.halinGraph ≃g T.rotate.halinGraph where
  toFun := (rotateMap T).vertex
  invFun := (rotateMap T.rotate.rotate).vertex ∘ (rotateMap T.rotate).vertex
  left_inv := rotate_left_inv T
  right_inv := rotate_left_inv T.rotate
  map_rel_iff' := by
    intro u v
    refine ⟨fun e => ?_, (rotateMap T).graphCopy.toHom.map_adj⟩
    have step := (rotateMap T.rotate).graphCopy.toHom.map_adj e
    have step' := (rotateMap T.rotate.rotate).graphCopy.toHom.map_adj step
    change T.halinGraph.Adj
      ((rotateMap T.rotate.rotate).vertex ((rotateMap T.rotate).vertex ((rotateMap T).vertex u)))
      ((rotateMap T.rotate.rotate).vertex ((rotateMap T.rotate).vertex ((rotateMap T).vertex v))) at step'
    simpa only [rotate_left_inv] using step'

private def shiftReverse (a b c d : Branch) :
    Wiring.Reindex (⟨a,b,.fork c d⟩ : PlaneTree).wires (⟨.fork a b,c,d⟩ : PlaneTree).wires :=
  (rotateMap ⟨a,b,.fork c d⟩).trans
    ((rotateMap ⟨b,.fork c d,a⟩).trans
      ((shiftMap c d a b).trans
        ((rotateMap ⟨c,d,.fork a b⟩).trans (rotateMap ⟨d,.fork a b,c⟩))))

private theorem shift_left_inv (a b c d : Branch) (v : (⟨.fork a b,c,d⟩ : PlaneTree).V) :
    (shiftReverse a b c d).vertex ((shiftMap a b c d).vertex v) = v := by
  rcases v with ⟨⟩ | (⟨⟩ | _ | _) | _ | _ <;> rfl

private theorem shift_right_inv (a b c d : Branch) (v : (⟨a,b,.fork c d⟩ : PlaneTree).V) :
    (shiftMap a b c d).vertex ((shiftReverse a b c d).vertex v) = v := by
  rcases v with ⟨⟩ | _ | _ | (⟨⟩ | _ | _) <;> rfl

/-- Shifting the root across an inner edge keeps precisely the same
ordinary Halin graph, up to relabeling. -/
def shiftIso (a b c d : Branch) :
    (⟨.fork a b,c,d⟩ : PlaneTree).halinGraph ≃g (⟨a,b,.fork c d⟩ : PlaneTree).halinGraph where
  toFun := (shiftMap a b c d).vertex
  invFun := (shiftReverse a b c d).vertex
  left_inv := shift_left_inv a b c d
  right_inv := shift_right_inv a b c d
  map_rel_iff' := by
    intro u v
    refine ⟨fun e => ?_, (shiftMap a b c d).graphCopy.toHom.map_adj⟩
    have step := (shiftReverse a b c d).graphCopy.toHom.map_adj e
    change (⟨.fork a b,c,d⟩ : PlaneTree).halinGraph.Adj
      ((shiftReverse a b c d).vertex ((shiftMap a b c d).vertex u))
      ((shiftReverse a b c d).vertex ((shiftMap a b c d).vertex v)) at step
    simpa only [shift_left_inv] using step

/-- A plane tree with four leaves gives the unique six-vertex graph.
The possible rooted presentations differ only by cyclic rotation. -/
theorem prism_shape_of_four (T : PlaneTree) (h : T.leaves = 4) :
    Nonempty (T.halinGraph ≃g prismShape.halinGraph) := by
  obtain ⟨a,b,c⟩ := T
  have pa := a.leaves_pos
  have pb := b.leaves_pos
  have pc := c.leaves_pos
  change a.leaves + b.leaves + c.leaves = 4 at h
  by_cases a2 : a.leaves = 2
  · have b1 : b = .leaf := Branch.eq_leaf_of_leaves_one (by omega)
    have c1 : c = .leaf := Branch.eq_leaf_of_leaves_one (by omega)
    rw [Branch.eq_fork_leaves_of_leaves_two a2, b1, c1]
    exact ⟨rotateIso _⟩
  · by_cases b2 : b.leaves = 2
    · have a1 : a = .leaf := Branch.eq_leaf_of_leaves_one (by omega)
      have c1 : c = .leaf := Branch.eq_leaf_of_leaves_one (by omega)
      rw [a1, Branch.eq_fork_leaves_of_leaves_two b2, c1]
      exact ⟨(rotateIso _).trans (rotateIso _)⟩
    · have a1 : a = .leaf := Branch.eq_leaf_of_leaves_one (by omega)
      have b1 : b = .leaf := Branch.eq_leaf_of_leaves_one (by omega)
      have c2 : c = .fork .leaf .leaf := Branch.eq_fork_leaves_of_leaves_two (by omega)
      rw [a1,b1,c2]
      exact ⟨SimpleGraph.Iso.refl (G := prismShape.halinGraph)⟩

end PlaneTree

end Halin
