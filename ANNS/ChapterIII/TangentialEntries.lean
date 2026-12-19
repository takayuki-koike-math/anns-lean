module

public import ANNS.ChapterIII.FiberTranslation

/-! # ANNS III.2.101. All tangential and mixed distributional Hessian entries vanish -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open ANNS.ChapterIII.Jacobian

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {W : Opens (H p)} {F : H p → H n}

namespace Axes

open PotentialCurrent Poles Hypersurface
open scoped Laplacian
variable {i j : Fin 2}

open OneOne Plurisubharmonic.Representation

def distribution (i : Fin 2) := regular MeasureTheory.volume plane (lift (realValue (logCoord i)))

theorem distribution_weight (i : Fin 2) :
    LocallyIntegrableOn (lift (realValue (logCoord i))) plane MeasureTheory.volume :=
  Complex.ofRealCLM.locallyIntegrableOn_comp (potential i).integrable

theorem vertical (i : Fin 2) (φ : Test plane) (he : i ≠ j) :
    distribution i φ =
      ∫ s : ℂ, ((Real.log (‖s‖ ^ 2)) : ℂ) * ∫ t : ℂ, φ (fiber j i s t) := by
  rw [distribution,regular_apply _ (distribution_weight i),
    fubini he.symm (regular_integrable _ (distribution_weight i) φ)]
  apply integral_congr_ae (Eventually.of_forall ?_)
  intro s
  rw [← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall ?_)
  intro t
  change (realValue (logCoord i) (fiber j i s t) : ℂ) * _ = _
  rw [log_real,fiber_snd he.symm]

theorem tangential (he : i ≠ j) (v : ℂ) :
    currentDirection plane (v • e j) (distribution i) = 0 := by
  apply ContinuousLinearMap.ext
  intro φ
  rw [currentDirection_apply,vertical i _ he]
  simp only [directional_integral he.symm,mul_zero,integral_zero,neg_zero]
  rfl

theorem partial_zero (he : i ≠ j) (a : Side) :
    partialOp (currentDirection plane) a j (distribution i) = 0 := by
  have h := tangential he 1
  rw [one_smul] at h
  rw [partialOp_apply,h,tangential he,smul_zero,zero_add,smul_zero]

theorem off_normal (i a b : Fin 2) (he : (a,b) ≠ (i,i)) :
    entries (distribution i) a b = 0 := by
  rw [entries,Matrix.of_apply]
  by_cases hb : i = b
  · have ha : i ≠ a := fun h ↦ he (by subst a b; rfl)
    rw [partial_comm (current_comm plane),partial_zero ha,map_zero]
  rw [partial_zero hb,map_zero]

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
