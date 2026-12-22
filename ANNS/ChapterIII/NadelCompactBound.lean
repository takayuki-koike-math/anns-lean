module

public import ANNS.ChapterIII.NadelMass

/-! # ANNS III.2.134. Compact domination with a continuous perturbation of a singular weight -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {φ ψ : X → EReal} {f g : X → ℂ} {x : X} {U V : Opens X}

theorem compact_weight {K : Set X} (hk : IsCompact K) (hu : K ⊆ U)
    {q δ r m : X → ℝ} (hq : ContinuousOn q K) (hn : ∀ y ∈ K,0 ≤ q y)
    (hd : ContinuousOn δ K) (hφ : ∀ᵐ y ∂μ, φ y + δ y = (r y : EReal))
    (hm : AEStronglyMeasurable m μ) (ho : ∀ y ∉ K, m y = 0)
    (he : ∀ y ∈ K, m y = q y * ‖f y‖ ^ 2 * Real.exp (-r y))
    (hi : (∫⁻ y in (U : Set X), density f φ y ∂μ) < ⊤) : Integrable m μ := by
  obtain ⟨C,hC⟩ := (hk.image_of_continuousOn (hq.mul hd.neg.rexp)).bddAbove
  have hp : 0 ≤ᵐ[μ] m := by
    filter_upwards with y
    by_cases hy : y ∈ K
    · rw [he y hy]
      exact mul_nonneg (mul_nonneg (hn y hy) (sq_nonneg _)) (Real.exp_pos _).le
    exact le_of_eq (ho y hy).symm
  refine ⟨hm,(hasFiniteIntegral_iff_ofReal hp).mpr ?_⟩
  rw [← lintegral_indicator U.isOpen.measurableSet] at hi
  apply finite_domination (C := C) hi
  filter_upwards [hφ] with y hy
  by_cases hk' : y ∈ K
  · rw [indicator_of_mem (hu hk'),he y hk',ENNReal.ofReal_mul
      (mul_nonneg (hn _ hk') (sq_nonneg _)),ENNReal.ofReal_mul (hn _ hk'),
      ← EReal.exp_coe, EReal.coe_neg,← hy,
      EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)),
      sub_eq_add_neg,EReal.exp_add,← EReal.coe_neg,EReal.exp_coe]
    calc
      _ = ENNReal.ofReal (q y * Real.exp (-δ y)) * density f φ y := by
        rw [ENNReal.ofReal_mul (hn _ hk'),density]
        ac_rfl
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem _ hk'))) _
  simp [ho _ hk']

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
