-- trureturing-ref: a622a3d3b2571a9fed0d1eeca54ae014c222e49b
import Target
import D5.S3.Combinatorics.Graph.Domination.PaletaRepairSpread
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Find

open scoped symmDiff
open D5.S3.Combinatorics.CayleySumCodes
open D5.S3.Combinatorics.Graph.Domination

private theorem perfectCode_iff {V : Type} (G : SimpleGraph V) (C : Set V) :
    PerfectCodeTransversal.IsPerfectCode G C ↔ Paleta57.IsPerfectCode G C := by
  unfold PerfectCodeTransversal.IsPerfectCode Paleta57.IsPerfectCode
  exact forall_congr' fun _ => existsUnique_congr fun _ =>
    and_congr Iff.rfl (or_congr eq_comm Iff.rfl)

private theorem edge_endpoints {V : Type} (G : SimpleGraph V) (e : G.edgeSet) :
    ∃ u v, G.Adj u v ∧ s(u, v) = e.val := by
  obtain ⟨⟨u, v⟩, he⟩ := Sym2.mk_surjective e.val
  change s(u, v) = e.val at he
  have hmem : s(u, v) ∈ G.edgeSet := by
    simpa only [he] using e.property
  exact ⟨u, v, SimpleGraph.mem_edgeSet.mp hmem, he⟩

private theorem repairCost_exists {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (hrepair : Paleta.FullyRepairable G) (D : Finset V) {u v : V} (huv : G.Adj u v) :
    ∃ n, Paleta.RepairCost G D u v n := by
  classical
  let costs : ℕ → Prop := fun n =>
    ∃ E : Finset V, PerfectCodeTransversal.IsPerfectCode (Paleta.deleteEdge G u v) (E : Set V) ∧
      (D ∆ E).card = n
  have hcost : ∃ n, costs n := by
    obtain ⟨E, hE⟩ := hrepair u v huv
    exact ⟨(D ∆ E).card, E, hE, rfl⟩
  exact ⟨Nat.find hcost, Nat.find_spec hcost, fun _ hn => Nat.find_min' hcost hn⟩

private theorem edgeCost_eq {V : Type} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {D : Finset V} {u v : V} {n : ℕ} (h : Paleta.RepairCost G D u v n) :
    Paleta57.edgeCost G (D : Set V) (s(u, v)) = (n : ℕ∞) := by
  unfold Paleta57.edgeCost
  apply le_antisymm
  · obtain ⟨E, hE, hcard⟩ := h.1
    have hcode : Paleta57.IsPerfectCode (G.deleteEdges {s(u, v)}) (E : Set V) :=
      (perfectCode_iff _ _).mp hE
    calc
      _ ≤ (((D : Set V) ∆ (E : Set V)).ncard : ℕ∞) := iInf₂_le (E : Set V) hcode
      _ = (n : ℕ∞) := by rw [← Finset.coe_symmDiff, Set.ncard_coe_finset, hcard]
  · refine le_iInf₂ ?_
    intro C hC
    obtain ⟨E, rfl⟩ := (Set.toFinite C).exists_finset_coe
    rw [← Finset.coe_symmDiff, Set.ncard_coe_finset]
    exact ENat.natCast_le_natCast.mpr (h.2 ⟨E, (perfectCode_iff _ _).mpr hC, rfl⟩)

private theorem worstCost_eq {V : Type} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hrepair : Paleta.FullyRepairable G) {D : Finset V} {r : ℕ} (h : Paleta.CodeWorst G D r) :
    Paleta57.worstCost G (D : Set V) = (r : ℕ∞) := by
  unfold Paleta57.worstCost
  apply le_antisymm
  · refine iSup_le ?_
    intro e
    obtain ⟨u, v, huv, he⟩ := edge_endpoints G e
    obtain ⟨n, hn⟩ := repairCost_exists hrepair D huv
    rw [← he, edgeCost_eq hn]
    exact ENat.natCast_le_natCast.mpr (h.2 ⟨u, v, huv, hn⟩)
  · obtain ⟨u, v, huv, hn⟩ := h.1
    let e : G.edgeSet := ⟨s(u, v), SimpleGraph.mem_edgeSet.mpr huv⟩
    exact le_iSup_of_le e (le_of_eq (edgeCost_eq hn).symm)

-- The existence of a worst repair cost for every initial code lets the
-- upstream extrema bound all the set-indexed costs.
private theorem codeWorst_exists {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hrepair : Paleta.FullyRepairable G) (hedge : ∃ u v, G.Adj u v) (D : Finset V) :
    ∃ r, Paleta.CodeWorst G D r := by
  classical
  let costs : Set ℕ := {n | ∃ u v, G.Adj u v ∧ Paleta.RepairCost G D u v n}
  obtain ⟨u, v, huv⟩ := hedge
  obtain ⟨n, hn⟩ := repairCost_exists hrepair D huv
  have hwitness : n ∈ costs := ⟨u, v, huv, hn⟩
  have hbound : ∀ m ∈ costs, m ≤ Fintype.card V := by
    rintro m ⟨x, y, _, hm⟩
    obtain ⟨E, _, hcard⟩ := hm.1
    rw [← hcard]
    exact Finset.card_le_univ (D ∆ E)
  let r := Nat.findGreatest (fun m => m ∈ costs) (Fintype.card V)
  have hr : IsGreatest costs r := by
    refine ⟨Nat.findGreatest_spec (P := fun m => m ∈ costs) (hbound n hwitness) hwitness, ?_⟩
    intro m hm
    exact Nat.le_findGreatest (P := fun m => m ∈ costs) (hbound m hm) hm
  exact ⟨r, hr⟩

private theorem extrema_eq {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hrepair : Paleta.FullyRepairable G) (hedge : ∃ u v, G.Adj u v) {lo hi : ℕ}
    (h : Paleta.RepairExtrema G lo hi) :
    Paleta57.minWorstCost G = (lo : ℕ∞) ∧ Paleta57.maxWorstCost G = (hi : ℕ∞) := by
  obtain ⟨hlo, hhi⟩ := h
  have bounds (C : Set V) (hC : Paleta57.IsPerfectCode G C) :
      (lo : ℕ∞) ≤ Paleta57.worstCost G C ∧ Paleta57.worstCost G C ≤ (hi : ℕ∞) := by
    obtain ⟨D, rfl⟩ := (Set.toFinite C).exists_finset_coe
    obtain ⟨r, hr⟩ := codeWorst_exists hrepair hedge D
    rw [worstCost_eq hrepair hr]
    have hm : r ∈ {n | ∃ D : Finset V,
        PerfectCodeTransversal.IsPerfectCode G (D : Set V) ∧ Paleta.CodeWorst G D n} :=
      ⟨D, (perfectCode_iff _ _).mpr hC, hr⟩
    exact ⟨ENat.natCast_le_natCast.mpr (hlo.2 hm), ENat.natCast_le_natCast.mpr (hhi.2 hm)⟩
  constructor
  · unfold Paleta57.minWorstCost
    refine le_antisymm ?_ (le_iInf₂ fun C hC => (bounds C hC).1)
    obtain ⟨D, hD, hr⟩ := hlo.1
    exact iInf₂_le_of_le (D : Set V) ((perfectCode_iff _ _).mp hD)
      (le_of_eq (worstCost_eq hrepair hr))
  · unfold Paleta57.maxWorstCost
    refine le_antisymm (iSup₂_le fun C hC => (bounds C hC).2) ?_
    obtain ⟨D, hD, hr⟩ := hhi.1
    exact le_iSup₂_of_le (D : Set V) ((perfectCode_iff _ _).mp hD)
      (le_of_eq (worstCost_eq hrepair hr).symm)

theorem wishpool_solution : wishpool_target_prop := by
  intro M
  obtain ⟨V, fV, dV, G, lo, hi, hconn, hedge, hcode, hrepair, hextrema, hspread⟩ :=
    Paleta.repair_spread_unbounded M
  letI : Fintype V := fV
  letI : DecidableEq V := dV
  refine ⟨V, fV, G, hconn, ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, v, huv⟩ := hedge
    exact ⟨s(u, v), SimpleGraph.mem_edgeSet.mpr huv⟩
  · obtain ⟨D, hD⟩ := hcode
    exact ⟨(D : Set V), (perfectCode_iff _ _).mp hD⟩
  · intro e
    obtain ⟨u, v, huv, he⟩ := edge_endpoints G e
    obtain ⟨D, hD⟩ := hrepair u v huv
    rw [← he]
    exact ⟨(D : Set V), (perfectCode_iff _ _).mp hD⟩
  · obtain ⟨hlo, hhi⟩ := extrema_eq hrepair hedge hextrema
    rw [hlo, hhi, ← ENat.natCast_add, ENat.natCast_lt_natCast]
    omega
