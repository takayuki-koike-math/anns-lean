module

public import ANNS.ChapterIII.SeriesParts
public import ANNS.ChapterIII.RestrictionCurrent

/-! # ANNS III.2.100. Decreasing approximations converge across the singular set. -/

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

def wedge (Ω : Opens (H n)) (ha : P.Admissible u) : Field (Current Ω) n :=
  Frame.dd (P.weighted Ω (P.mass ha))

theorem wedge_type (Ω : Opens (H n)) (ha : P.Admissible u) :
    P.wedge Ω ha ∈ forms (Current Ω) n (n-p+1) (n-p+1) :=
  dd_type (P.weighted_type _ _)

theorem wedge_real (Ω : Opens (H n)) (ha : P.Admissible u) :
    barField (barCurrent Ω) (P.wedge Ω ha) = P.wedge Ω ha :=
  dd_real (P.weighted_real _ _)

theorem wedge_closed (Ω : Opens (H n)) (ha : P.Admissible u) :
    d (currentDirection Ω) (P.wedge Ω ha) = 0 :=
  PotentialCurrent.closed_iddbar _

theorem wedge_apply (ha : P.Admissible u) (η : Field (Test Ω) n) :
    action Ω (P.wedge Ω ha) η =
      Complex.I * P.functional Ω (P.mass ha) (onTests Ω .hol (onTests Ω .anti η)) := by
  rw [wedge,dd_apply (P.weighted_type _ _),weighted_action]

theorem weighted_limit (h : Descent U u G) (hf : P.Inside U) (ha : P.Admissible u)
    (η : Field (Test Ω) n) :
    Tendsto (fun j ↦ P.functional Ω (P.smooth_mass hf (h.differentiable j).continuousOn) η)
      atTop (𝓝 (P.functional Ω (P.mass ha) η)) := by
  simp_rw [functional_apply]
  have h₀ := P.smooth_mass hf (h.differentiable 0).continuousOn
  refine tendsto_tsum_of_dominated_convergence
    ((P.absolute (P.mass ha) η).add (P.absolute h₀ η))
    (fun i => (P.sheet i).integral_tendsto h (hf.maps i) (ha.piece i) η)
    (Eventually.of_forall fun j i => ?_)
  let Q := P.sheet i
  have hu := (Q.integrable_test (ha.piece i).integrable η).norm
  have hv := (Q.integrable_test (h₀.piece i) η).norm
  change ‖∫ z in Q.box,Q.atPoint (G j) η z‖ ≤
    (∫ z in Q.box,‖Q.atPoint (realValue u) η z‖) + (∫ z in Q.box,‖Q.atPoint (G 0) η z‖)
  rw [← integral_add hu hv]
  exact norm_integral_le_of_norm_le (hu.add hv) (Q.test_bound h (hf.maps i) (ha.piece i) η j)

theorem wedge_limit (h : Descent U u G) (hf : P.Inside U) (ha : P.Admissible u)
    (η : Field (Test Ω) n) :
    Tendsto (fun j ↦ action Ω
      (Frame.dd (P.weighted Ω (P.smooth_mass hf (h.differentiable j).continuousOn))) η)
      atTop (𝓝 (action Ω (P.wedge Ω ha) η)) := by
  simp_rw [dd_apply (P.weighted_type _ _),weighted_action,wedge_apply]
  exact (P.weighted_limit h hf ha _).const_mul _

end Series

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
