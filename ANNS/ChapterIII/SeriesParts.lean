module

public import ANNS.ChapterIII.SeriesCurrent
public import ANNS.ChapterIII.FamilyByParts

/-! # ANNS III.2.100. The formula for smooth weights uses Stokes only for the total current. -/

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

theorem multiply_weight (hm : P.L1 g) (hg : ContDiffOn ℝ ∞ g Ω)
    (η : Field (Test Ω) n) :
    P.functional Ω hm η =
      P.functional Ω P.one (multiply (scalar Ω (smoothScalar hg)) η) := by
  rw [functional_apply,functional_apply]
  refine tsum_congr fun i ↦ ?_
  let Q := P.sheet i
  change (∫ z in Q.box,Q.atPoint g η z) =
    ∫ z in Q.box,Q.atPoint (fun _ ↦ 1) (multiply (scalar Ω (smoothScalar hg)) η) z
  apply integral_congr_ae
  filter_upwards with z
  rw [Piece.atPoint,Piece.atPoint,ev_multiply,scalar_eval,smul_mul_assoc,one_mul]
  by_cases hx : Q.F z ∈ Ω
  · rw [map_smul,(smoothScalar_eq hg hx).eq_of_nhds,smul_eq_mul,lift]
    simp only [Complex.ofReal_one]
    ring
  rw [ev_zero η hx,smul_zero,map_zero,mul_zero,mul_zero]

theorem smooth_wedge (hs : Stokes (P.functional Ω P.one)) (hm : P.L1 g)
    (hg : ContDiffOn ℝ ∞ g Ω) (η : Field (Test Ω) n) :
    action Ω (Frame.dd (P.weighted Ω hm)) η =
      P.functional Ω P.one (multiply (smoothForm hg) η) := by
  rw [dd_apply (P.weighted_type _ _),weighted_action,P.multiply_weight hm hg,
    by_parts (separate (P.bidim _ _) hs),smoothForm,multiply_smul,map_smul,smul_eq_mul]

theorem pluri_zero (hs : Stokes (P.functional Ω P.one)) (hm : P.L1 g)
    (hg : ContDiffOn ℝ ∞ g Ω) (hh : Pluriharmonic.On Ω (lift g)) :
    Frame.dd (P.weighted Ω hm) = 0 := by
  apply action_ext
  intro φ a
  have hz : multiply 0 (φ ⊗ₜ[ℂ] a) = 0 := by
    apply includeForm_injective Ω
    rw [include_multiply,zero_mul,map_zero]
  rw [smooth_wedge P hs hm hg,smoothForm_zero hg hh,hz,map_zero,map_zero]
  rfl

end Series

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
