module

public import ANNS.ChapterIII.SeriesLimit
public import ANNS.ChapterIII.WedgeLimit

/-! # ANNS III.2.100. Positivity, smooth approximation and independence of the partition. -/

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

open Bidegree.WithFrame Bidegree.WithFrame.Connection Hypersurface

variable {G : ℕ → H n → ℝ}

theorem smooth_positive (hp : 0 < p) (hs : Stokes (P.functional Ω P.one))
    (hm : P.L1 g) (hg : ContDiffOn ℝ ∞ g Ω) (h : Psh Ω (Plane.ofReal g)) :
    NonnegativeTests (p-1) (Frame.dd (P.weighted Ω hm)) := by
  apply measure_test
  intro A hA φ hφ
  rw [P.smooth_wedge hs hm hg,functional_apply]
  apply tsum_nonneg
  intro i
  let Q := P.sheet i
  change 0 ≤ ∫ z in Q.box, Q.atPoint (fun _ ↦ 1) (multiply (smoothForm hg) (rowTest hA φ)) z
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem Q.compact.measurableSet] with z hz
  rw [Piece.atPoint,Complex.ofReal_one,mul_one]
  exact mul_nonneg ((nonneg_iff_coeff _).mpr ⟨_,Q.nonneg z hz,rfl⟩)
    (positive_test hp (Q.L z) hg h hA hφ _)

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

theorem weighted_unique {P' : Series p n} (he : P.functional Ω P.one = P'.functional Ω P'.one)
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

theorem wedge_unique {P' : Series p n} (he : P.functional Ω P.one = P'.functional Ω P'.one)
    (hi : Ω ≤ U) (h : Descent U u G) (hf : P.Inside U) (hf' : P'.Inside U)
    (ha : P.Admissible u) (ha' : P'.Admissible u) :
    P.wedge Ω ha = P'.wedge Ω ha' :=
  congrArg Frame.dd (P.weighted_unique he hi h hf hf' ha ha')

end Series

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
