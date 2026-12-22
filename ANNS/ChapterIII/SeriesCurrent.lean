module

public import ANNS.ChapterIII.SeriesTest

/-! # ANNS III.2.100. An order-zero current of pure bidimension from a summable family. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}


namespace Series

variable (P : Series p n)


def functional (Ω : Opens (H n)) (hg : P.L1 g) : Field (Test Ω) n →ₗ[ℂ] ℂ where
  toFun η := ∑' i,(P.sheet i).integral (hg.piece i) η
  map_add' η θ := by simp only [map_add,(P.summable hg η).tsum_add (P.summable hg θ)]
  map_smul' c η := by simp only [map_smul,RingHom.id_apply,smul_eq_mul,tsum_mul_left]

theorem functional_apply (hg : P.L1 g) (η : Field (Test Ω) n) :
    P.functional Ω hg η = ∑' i,(P.sheet i).integral (hg.piece i) η := rfl

theorem bound (hg : P.L1 g) (w : Alg n) (φ : Test Ω) :
    ‖P.functional Ω hg (φ ⊗ₜ[ℂ] w)‖ ≤
      (∑' i, ∫ z in (P.sheet i).box, ‖(P.sheet i).coeff g w z‖) *
        ‖TestFunction.toBoundedContinuousFunctionCLM ℂ φ‖ := by
  rw [functional_apply,← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm (P.summable hg _).norm).trans ?_
  exact Summable.tsum_le_tsum (fun i => (P.sheet i).coefficient_bound (hg.piece i) w φ)
    (P.summable hg _).norm ((P.coefficients hg w).mul_right _)

theorem isCurrent (Ω : Opens (H n)) (hg : P.L1 g) : IsCurrent (P.functional Ω hg) := by
  intro w
  let L := (P.functional Ω hg).comp (TensorProduct.mk ℂ (Test Ω) (Alg n) |>.flip w)
  change Continuous L
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt,map_zero]
  refine squeeze_zero_norm (fun φ => P.bound hg w φ) ?_
  simpa only [map_zero,norm_zero,mul_zero] using (tendsto_const_nhds
    (x := ∑' i, ∫ z in (P.sheet i).box, ‖(P.sheet i).coeff g w z‖)).mul
    ((TestFunction.toBoundedContinuousFunctionCLM ℂ :
      Test Ω →L[ℂ] (H n →ᵇ ℂ)).continuous.continuousAt (x := 0)).norm

theorem bidim (Ω : Opens (H n)) (hg : P.L1 g) : Bidimension p p (P.functional Ω hg) := by
  intro r s hn η hη
  rw [functional_apply]
  have hzero (i : P.ι) := (P.sheet i).pure (hg.piece i) hn η hη
  simp only [hzero,tsum_zero]

def weighted (Ω : Opens (H n)) (hg : P.L1 g) : Field (Current Ω) n :=
  reconstruct (P.isCurrent Ω hg)

theorem weighted_action (Ω : Opens (H n)) (hg : P.L1 g) :
    action Ω (P.weighted Ω hg) = P.functional Ω hg :=
  action_reconstruct _

theorem weighted_type (Ω : Opens (H n)) (hg : P.L1 g) :
    P.weighted Ω hg ∈ forms (Current Ω) n (n-p) (n-p) :=
  reconstruct_type _ (P.bidim Ω hg)

theorem weighted_real (Ω : Opens (H n)) (hg : P.L1 g) :
    barField (barCurrent Ω) (P.weighted Ω hg) = P.weighted Ω hg := by
  apply action_ext
  intro φ v
  rw [action_bar,weighted_action,functional_apply,functional_apply,Complex.conj_tsum]
  exact tsum_congr fun i => by rw [(P.sheet i).real,starRingEnd_self_apply]


end Series

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
