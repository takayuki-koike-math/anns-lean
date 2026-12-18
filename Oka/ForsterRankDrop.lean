module

public import Oka.ForsterRankSelection

/-! A quotient killing the chosen vectors lowers the dimension-plus-rank bound by one. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank AnalyticDimension
variable {X : AnalyticSpace} {M N L : SheafOfModules.{0} X.R} {n d k j : ℕ} {x : X}
variable {E F K Z : Set X} {I J : Type} [Fintype I] [Fintype J]

open AnalyticSets

/-- The local generator number is bounded by k. Each positive rank locus
has dimension at most k minus that rank. -/
def Estimate (M : SheafOfModules.{0} X.R) (k : ℕ) : Prop :=
  BoundedBy M k ∧ ∀ j, 0 < j → j ≤ k → Bounded X.A (rankLocus M j) (k-j)

theorem estimate_of_bounded (b : Bounded X.A univ d) (r : BoundedBy M n) :
    Estimate M (n+d) := by
  refine ⟨fun x => (r x).trans (Nat.le_add_right n d),fun j _ _ => ?_⟩
  by_cases h : j ≤ n
  · exact (b.subset (subset_univ _)).weaken (by omega)
  intro x t
  exact (h (le_trans t (r x))).elim

theorem hit_component (h : Hits M E j) (l : ∀ x ∈ E, number N x < number M x)
    (z : Z ∈ components X.A (rankLocus M j)) (i : Z ⊆ rankLocus N j) :
    Z ⊆ rankLocus M (j+1) := by
  by_contra t
  obtain ⟨x,hx,u,w⟩ := h Z z t
  exact (l x u).not_ge (w.le.trans (i hx))

theorem estimate_drop (m : Coherent X.R M) (a : Estimate M (k+1))
    (h : ∀ j, 0 < j → j ≤ k+1 → Hits M E j) (b : Coherent X.R N) (f : M ⟶ N) [Epi f]
    (l : ∀ x ∈ E, number N x < number M x) : Estimate N k := by
  constructor
  · intro x
    by_contra! u
    have r := rank_analytic m (k+1)
    have t : x ∈ ⋃₀ components X.A (rankLocus M (k+1)) := by
      rw [AnalyticSets.cover X.atlas r]
      exact rank_mono m f _ u
    obtain ⟨Z,z,hx⟩ := t
    have e := (a.2 (k+1) (Nat.succ_pos _) le_rfl).subset z.1.2.2
    rw [Nat.sub_self] at e
    have w := zero_irreducible X.atlas z.1.1 z.1.2.1 e
    have i : Z ⊆ rankLocus N (k+1) := fun y hy => (w hx hy) ▸
      (show x ∈ rankLocus N (k+1) from u)
    have t : k+1+1 ≤ number M x := hit_component (h _ (Nat.succ_pos _) le_rfl) l z i hx
    exact (Nat.lt_succ_self _).not_ge (t.trans (a.1 x))
  intro j hj jk
  have c := a.2 j hj (by omega)
  rw [show k+1-j = k-j+1 by omega] at c
  apply AnalyticDimension.cut X.atlas (rank_analytic m _) c (rank_analytic b _) (rank_mono m f j)
  intro Z z i
  have u := (a.2 (j+1) (Nat.succ_pos _) (by omega)).subset
    (hit_component (h j hj (by omega)) l z i)
  rwa [Nat.succ_sub_succ_eq_sub] at u
end Oka.Grauert.Forster
