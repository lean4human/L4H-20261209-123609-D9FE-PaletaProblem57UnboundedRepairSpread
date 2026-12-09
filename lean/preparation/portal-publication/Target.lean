import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card

open scoped symmDiff

/-- Every closed neighborhood contains exactly one vertex of the code. -/
def Paleta57.IsPerfectCode {V : Type*} (G : SimpleGraph V) (C : Set V) : Prop :=
  ∀ v : V, ∃! c : V, c ∈ C ∧ (c = v ∨ G.Adj v c)

/-- A repair minimizes the symmetric-difference cardinality after deleting one edge.
On a finite vertex type the costs are cardinalities. The empty infimum is `⊤`. -/
noncomputable def Paleta57.edgeCost {V : Type*}
    (G : SimpleGraph V) (C : Set V) (e : Sym2 V) : ℕ∞ :=
  ⨅ (D : Set V) (_ : Paleta57.IsPerfectCode (G.deleteEdges {e}) D),
    ((C ∆ D).ncard : ℕ∞)

/-- The worst single-edge repair cost for a fixed initial code. -/
noncomputable def Paleta57.worstCost {V : Type*}
    (G : SimpleGraph V) (C : Set V) : ℕ∞ :=
  ⨆ e : G.edgeSet, Paleta57.edgeCost G C e.val

noncomputable def Paleta57.minWorstCost {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (C : Set V) (_ : Paleta57.IsPerfectCode G C), Paleta57.worstCost G C

noncomputable def Paleta57.maxWorstCost {V : Type*} (G : SimpleGraph V) : ℕ∞ :=
  ⨆ (C : Set V) (_ : Paleta57.IsPerfectCode G C), Paleta57.worstCost G C

/-- Paleta's Problem 57, second clause. The finite budgets satisfy
`M < Rmax - Rmin` exactly when `Rmin + M < Rmax`. -/
def wishpool_target_prop : Prop :=
  ∀ M : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    G.Connected ∧ G.edgeSet.Nonempty ∧
    (∃ C : Set V, Paleta57.IsPerfectCode G C) ∧
    (∀ e : G.edgeSet, ∃ D : Set V, Paleta57.IsPerfectCode (G.deleteEdges {e.val}) D) ∧
    Paleta57.minWorstCost G + (M : ℕ∞) < Paleta57.maxWorstCost G
