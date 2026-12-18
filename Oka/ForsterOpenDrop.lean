module

public import Oka.ForsterOpenEstimate

/-! Dropping the bound on an open subset, without a bound on the complement. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank AnalyticDimension AnalyticSets
variable {X : AnalyticSpace} {M N L : SheafOfModules.{0} X.R} {n d k j : ℕ} {x : X}
variable {E F K Z : Set X} {I J : Type} [Fintype I] [Fintype J]
variable {U : Set X}

theorem cuts_on_drop (m : Coherent X.R M) (a : EstimateOn M U (k+1))
    (w : CutsOn M U E (k+1)) (f : M ⟶ N) [Epi f]
    (l : ∀ x ∈ E, number N x < number M x) : EstimateOn N U k := by
  have inc (j : ℕ) (p : 0 < j) (v : j ≤ k+1) (Z : Set X)
      (z : Z ∈ components X.A (rankLocus M j)) (h : (Z ∩ U).Nonempty)
      (i : Z ⊆ rankLocus N j) : Z ⊆ rankLocus M (j+1) := by
    by_contra t
    obtain ⟨x,hx,r,e⟩ := w j p v Z z h t
    exact (l x r).not_ge (e.le.trans (i hx))
  constructor
  · intro x hx
    by_contra! u
    have t : x ∈ ⋃₀ components X.A (rankLocus M (k+1)) := by
      rw [AnalyticSets.cover X.atlas (rank_analytic m _)]
      exact rank_mono m f _ u
    obtain ⟨Z,z,hz⟩ := t
    have h : (Z ∩ U).Nonempty := ⟨x,hz,hx⟩
    have e := a.2 (k+1) (Nat.succ_pos _) le_rfl Z z.1 h
    rw [Nat.sub_self] at e
    have r := zero_irreducible X.atlas z.1.1 z.1.2.1 e
    have i : Z ⊆ rankLocus N (k+1) := fun y hy => (r hz hy) ▸
      (show x ∈ rankLocus N (k+1) from u)
    have b : k+1+1 ≤ number M x := inc _ (Nat.succ_pos _) le_rfl Z z h i hz
    exact (Nat.lt_succ_self _).not_ge (b.trans (a.1 x hx))
  rintro j p v T t ⟨x,hx,r⟩
  obtain ⟨Z,z,i⟩ := bigger X.atlas (rank_analytic m j) (parts_mono (rank_mono m f j) t)
  have h : (Z ∩ U).Nonempty := ⟨x,i hx,r⟩
  by_cases s : Z ⊆ T
  · have e := inc j p (by omega) Z z h (s.trans t.2.2)
    have b := a.2 (j+1) (Nat.succ_pos _) (by omega) Z (parts_mono e
      (show Z ∈ parts X.A Z from ⟨z.1.1,z.1.2.1,Subset.rfl⟩)) h
    rw [Nat.succ_sub_succ_eq_sub] at b
    exact b.subset i
  have b := a.2 j p (by omega) Z z.1 h
  rw [show k+1-j = k-j+1 by omega] at b
  exact proper_bound X.atlas z.1.1 z.1.2.1 b t.1 ⟨i,s⟩
end Oka.Grauert.Forster
