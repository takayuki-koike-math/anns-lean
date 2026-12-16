module

public import ANNS.ChapterIII.HardyTaylorCompletion

/-! # ANNS III.1.27, pp. 378–379. Identification of the three extended operators -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 410000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open Oka.Preparation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K U : Set E} {r ρ : ℝ} {f g : E × W Unit → ℂ}

open UniformSpace
variable [CompactSpace ↥K] {hr : 0 < r}

theorem function_MX (n : ℕ) (x : X K Unit hr) {p : E × W Unit} (hp : p ∈ K ×ˢ ball 0 r) :
    function (MX n x) p = (line.symm p.2)^n * function x p :=
  multiply_function (regular_power K r n) x hp

variable [FiniteDimensional ℂ E]

theorem function_PX (n : ℕ) (x : X K Unit hr) (hU : IsOpen U) (hUK : U ⊆ K)
    {p : E × W Unit} (hp : p ∈ U ×ˢ ball 0 r) :
    function (PX n x) p = partialSum (function x) n p := by
  rw [function_PX_sum n x (p := p) ⟨hUK hp.1,hp.2⟩,partialSum]
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (fun c : ℂ ↦ c * (line.symm p.2)^k)
    (coeffX_function k x hU hUK hp.1)

theorem shifted_series (n : ℕ) (x : X K Unit hr) (hU : IsOpen U) (hUK : U ⊆ K)
    {p : E × W Unit} (hp : p ∈ U ×ˢ ball 0 r) :
    HasSum (fun k ↦ taylor (fun w ↦ function x (p.1,w)) (k+n) * (line.symm p.2)^k)
      (function (QX n x) p) := by
  have hw : ‖p.2‖ < r := by simpa [mem_ball] using hp.2
  obtain ⟨ρ,hρ,hρr⟩ := exists_between hw
  have hs := taylor_hasSum ((norm_nonneg _).trans hρ.le)
    (completed_slice_regular (QX n x) hU hUK hp.1 hρr) hρ.le
  have e (k : ℕ) : taylor (fun w ↦ function (QX n x) (p.1,w)) k =
      taylor (fun w ↦ function x (p.1,w)) (k+n) := by
    rw [← coeffX_function k _ hU hUK hp.1,coeffX_QX,coeffX_function _ _ hU hUK hp.1]
  simpa only [e] using hs

theorem function_QX (n : ℕ) (x : X K Unit hr) (hU : IsOpen U) (hUK : U ⊆ K)
    {p : E × W Unit} (hp : p ∈ U ×ˢ ball 0 r) :
    function (QX n x) p = tail (function x) n p := by
  have hw : ‖p.2‖ < r := by simpa [mem_ball] using hp.2
  obtain ⟨ρ,hρ,hρr⟩ := exists_between hw
  have hρ0 := (norm_nonneg _).trans hρ.le
  have hf : RegularOn U ρ (function x) :=
    (function_analytic x hU hUK).mono (Set.prod_mono (Subset.refl U) (closedBall_subset_ball hρr))
  have ht := slice_regular (tail_regular hρ0 hf n) hp.1
  exact (shifted_series n x hU hUK hp).unique
    (hasSum_tail hρ0 (g := fun w ↦ function x (p.1,w)) n ht hρ.le)

theorem polynomial_of_QX_eq_zero (n : ℕ) (x : X K Unit hr) (hU : IsOpen U) (hUK : U ⊆ K)
    (hx : QX n x = 0) :
    ∃ c : ℕ → E → ℂ, (∀ k, AnalyticOnNhd ℂ (c k) U) ∧
      ∀ p ∈ U ×ˢ ball 0 r, function x p = ∑ k ∈ Finset.range n, c k p.1 * (line.symm p.2)^k := by
  have hf : RegularOn U (r/2) (function x) :=
    (function_analytic x hU hUK).mono
      (Set.prod_mono (Subset.refl U) (closedBall_subset_ball (half_lt_self hr)))
  refine ⟨fun k z ↦ taylor (fun w ↦ function x (z,w)) k,
    taylor_regular (half_pos hr).le hf,fun p hp ↦ ?_⟩
  exact (congrArg (fun y : X K Unit hr ↦ function y p) ((QX_eq_zero_iff n x).mp hx)).trans
    (function_PX n x hU hUK hp)

end ANNS.ChapterIII.Hardy
