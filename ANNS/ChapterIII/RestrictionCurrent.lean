module

public import ANNS.ChapterIII.WeightedFamily
public import ANNS.ChapterIII.PositivePotentialCurrent

/-! # ANNS III.2.100. The actual d-closed real current i∂∂̄(u T_A) and weak convergence of its smooth approximants -/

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
  exact tendsto_finsetSum _ fun i _ ↦ (P.sheet i).integral_tendsto h (hf i) (ha i) η

theorem wedge_limit (h : Descent U u G) (hf : P.Inside U) (ha : P.Admissible u)
    (η : Field (Test Ω) n) :
    Tendsto (fun j ↦ action Ω
      (Frame.dd (P.weighted Ω (P.smooth_mass hf (h.differentiable j).continuousOn))) η)
      atTop (𝓝 (action Ω (P.wedge Ω ha) η)) := by
  simp_rw [dd_apply (P.weighted_type _ _),weighted_action,wedge_apply]
  exact (P.weighted_limit h hf ha _).const_mul _

end Family

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
