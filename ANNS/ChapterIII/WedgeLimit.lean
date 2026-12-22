module

public import ANNS.ChapterIII.WedgePositiveMeasure

/-! # ANNS III.2.100. The decreasing smooth wedges converge to the same semipositive restriction current -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}

namespace Family

variable (P : Family p n)

variable {G : ℕ → H n → ℝ}

theorem smooth_limit (hs : Stokes (P.functional Ω P.one)) (hi : Ω ≤ U)
    (h : Descent U u G) (hf : P.Inside U) (ha : P.Admissible u) (η : Field (Test Ω) n) :
    Tendsto (fun j ↦ P.functional Ω P.one
      (multiply (smoothForm ((h.differentiable j).mono hi)) η))
      atTop (𝓝 (action Ω (P.wedge Ω ha) η)) := by
  refine (P.wedge_limit h hf ha η).congr' (Eventually.of_forall fun j ↦ ?_)
  exact P.smooth_wedge hs _ ((h.differentiable j).mono hi) η

theorem wedge_positive (hp : 0 < p) (hs : Stokes (P.functional Ω P.one))
    (hi : Ω ≤ U) (h : Descent U u G) (hf : P.Inside U) (ha : P.Admissible u) :
    NonnegativeTests (p-1) (P.wedge Ω ha) := by
  apply measure_test
  intro A hA φ hφ
  refine ge_of_tendsto (P.wedge_limit h hf ha (rowTest hA φ))
    (Eventually.of_forall fun j ↦ ?_)
  exact (P.smooth_positive hp hs _ ((h.differentiable j).mono hi) ((h.psh j).mono hi)
    A hA).nonneg φ hφ

theorem weighted_unique {P' : Family p n} (he : P.functional Ω P.one = P'.functional Ω P'.one)
    (hi : Ω ≤ U) (h : Descent U u G) (hf : P.Inside U) (hf' : P'.Inside U)
    (ha : P.Admissible u) (ha' : P'.Admissible u) :
    P.weighted Ω (P.mass ha) = P'.weighted Ω (P'.mass ha') := by
  apply action_ext
  intro φ a
  rw [weighted_action,weighted_action]
  apply tendsto_nhds_unique (P.weighted_limit h hf ha (φ ⊗ₜ[ℂ] a))
  refine (P'.weighted_limit h hf' ha' _).congr' (Eventually.of_forall fun j ↦ ?_)
  dsimp only
  rw [P.multiply_weight _ ((h.differentiable j).mono hi),
    P'.multiply_weight _ ((h.differentiable j).mono hi),he]

theorem wedge_unique {P' : Family p n} (he : P.functional Ω P.one = P'.functional Ω P'.one)
    (hi : Ω ≤ U) (h : Descent U u G) (hf : P.Inside U) (hf' : P'.Inside U)
    (ha : P.Admissible u) (ha' : P'.Admissible u) :
    P.wedge Ω ha = P'.wedge Ω ha' :=
  congrArg Frame.dd (P.weighted_unique he hi h hf hf' ha ha')

end Family

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
