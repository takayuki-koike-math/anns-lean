module

public import ANNSUedaBridge.QuadraticExclusion

/-! # ANNS III.3.12. Exact finite comparison used on the way to the Yoccoz implication. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Quadratic
open SmallCycles
variable {θ : ℝ} {μ c : ℂ} {f g h : ℂ → ℂ} {n : ℕ}

open Brjuno

/-- Only a bound on a *finite* collection of return periods is tested. -/
def Clear (θ : ℝ) (N : ℕ) (r : ℝ) : Prop :=
  ∀ z ∈ ball (0:ℂ) r,
    (∀ m : ℕ, ‖(family θ)^[m] z‖ < 2) ∧
    ∀ m : ℕ, 0 < m → (m:ℝ) ≤ denoms θ N → (family θ)^[m] z = z → z = 0

/-- External comparison, [BC, Thm. 1] restricted to round balls. Trajectories
are bounded to avoid the escaping ray, and the finite exclusion includes period 1.
This is a proposition to supply, never an axiom or an instance. -/
def FiniteEstimate (θ : ℝ) : Prop :=
  ∀ (N : ℕ) (r : ℝ), 0 < r → Clear θ N r →
    Real.log r + ∑ n ∈ Finset.range (N+1), weight (denoms θ) n < 16

theorem Linearizable.clear (l : Linearizable θ) (h : Irrational θ) :
    ∃ r : ℝ, 0 < r ∧ ∀ N : ℕ, Clear θ N r := by
  obtain ⟨_,v⟩ := l
  obtain ⟨_,_,_,D,w⟩ := rotation_model (analytic θ) (rot_norm _) v
    (ball_mem_nhds 0 (by norm_num : (0:ℝ) < 2))
  obtain ⟨r,p,t⟩ := D.cleared_ball ((irrational_iff θ).mpr h) w
  exact ⟨r,p,fun _ z hz => ⟨(t z hz).1,fun m hm _ => (t z hz).2 m hm⟩⟩

theorem FiniteEstimate.subsum (bc : FiniteEstimate θ) (h : Irrational θ)
    {r : ℝ} (p : 0 < r) (w : ∀ N, Clear θ N r) (s : Finset ℕ) :
    ∑ n ∈ s, weight (denoms θ) n ≤ 16 - Real.log r := by
  let N := s.sup id
  have t : s ⊆ Finset.range (N+1) :=
    fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn))
  refine (Finset.sum_le_sum_of_subset_of_nonneg t
    (fun n _ _ => (returns h).weight_nonneg n)).trans ?_
  linarith [bc N r p (w N)]

theorem necessary (bc : FiniteEstimate θ) (h : Irrational θ)
    (l : Linearizable θ) : IsBrjuno θ := by
  obtain ⟨_,p,w⟩ := l.clear h
  exact (isBrjuno_iff _).mpr
    (summable_of_sum_le (returns h).weight_nonneg (bc.subsum h p w))

end Quadratic
end
end ANNS.ChapterIII.Dynamics
