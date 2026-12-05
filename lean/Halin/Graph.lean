import Halin.Reroot
import Mathlib.Combinatorics.SimpleGraph.LineGraph

namespace Halin.Wiring

variable {V W : Type*}

/-- Forget the names of the sockets and retain the resulting ordinary
simple graph. -/
def graph (A : Wiring V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ s t : Slot, A.Mates (u,s) (v,t)
  symm := ⟨fun {_ _} ⟨ne,s,t,h⟩ => ⟨ne.symm,t,s,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem graph_adj {A : Wiring V} {u v : V} :
    A.graph.Adj u v ↔ u ≠ v ∧ ∃ s t : Slot, A.Mates (u,s) (v,t) := Iff.rfl

def Reindex.graphCopy {A : Wiring V} {B : Wiring W} (m : Reindex A B) :
    A.graph.Copy B.graph where
  injective' := m.vertexInjective
  toHom :=
    { toFun := m.vertex
      map_rel' := by
        rintro u v ⟨ne,s,t,h⟩
        exact ⟨fun e => ne (m.vertexInjective e), m.slot u s, m.slot v t, m.pinMates h⟩ }

end Halin.Wiring
