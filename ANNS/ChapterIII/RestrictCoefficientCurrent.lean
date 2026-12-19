module

public import ANNS.ChapterIII.BiholomorphicPotential

/-! # ANNS III.2.100. Restriction by extension of test functions and commutation with both Dolbeault differentials -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent

open MeasureTheory Metric Filter Set ComplexTangent Bidegree TopologicalSpace
open scoped Topology ContDiff Classical ComplexOrder ComplexConjugate TensorProduct
open Positivity OneOne Hypersurface MeasureCoefficients Plurisubharmonic.Representation
open ComplexGeometry.AnalyticGeometry.Integration.Lelong (projection_separates
  projection_exists rowAction_matrix rowAction dir Matrix11 CoeffCurrent)

variable {n m k : ℕ} {Ω U V : Opens (H n)} {W : Opens (H m)}
    {f g r : H n → ℝ} {u v w : H n → WithBot ℝ} {x : H n}

def restrictScalar (_i : U ≤ V) : Current V →ₗ[ℂ] Current U :=
  (ANNS.Distribution.extend (TestFunction.monoCLM ℂ : Test U →L[ℂ] Test V)).toLinearMap

def restrict (i : U ≤ V) : CoeffCurrent V →ₗ[ℂ] CoeffCurrent U :=
  TensorProduct.map (restrictScalar i) LinearMap.id

theorem extend_eq (i : U ≤ V) (φ : Test U) : ⇑(TestFunction.monoCLM ℂ φ : Test V) = φ := by
  rw [TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,i⟩]

theorem restrict_direction (i : U ≤ V) (z : H n) (T : Current V) :
    restrictScalar i (currentDirection V z T) = currentDirection U z (restrictScalar i T) := by
  apply ContinuousLinearMap.ext
  intro φ
  change currentDirection V z T (TestFunction.monoCLM ℂ φ) = _
  rw [currentDirection_apply,currentDirection_apply]
  apply congrArg Neg.neg
  apply congrArg T
  apply TestFunction.ext
  intro y
  change testDirection V z (TestFunction.monoCLM ℂ φ) y =
    (TestFunction.monoCLM ℂ (testDirection U z φ) : Test V) y
  rw [extend_eq i,testDirection_eq,extend_eq i,testDirection_eq]

theorem restrict_partial (i : U ≤ V) (s : Side) (j : Fin n) (T : Current V) :
    restrictScalar i (partialOp (currentDirection V) s j T) =
      partialOp (currentDirection U) s j (restrictScalar i T) := by
  rw [partialOp_apply,map_smul,map_add,map_smul,restrict_direction,restrict_direction,
    partialOp_apply]

theorem restriction_commutes (i : U ≤ V) (s : Side) (S : CoeffCurrent V) :
    restrict i (onCurrents V s S) = onCurrents U s (restrict i S) := by
  induction S using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | tmul T a =>
    simp only [onCurrents,derivative,derive_simple,restrict,TensorProduct.map_tmul,
      LinearMap.id_apply,map_sum,restrict_partial]

theorem restrict_regular (i : U ≤ V) (hf : L1 V f) :
    restrictScalar i (regular MeasureTheory.volume V (lift f)) =
      regular MeasureTheory.volume U (lift f) := by
  have hi : LocallyIntegrableOn (lift f) V MeasureTheory.volume :=
    Complex.ofRealCLM.locallyIntegrableOn_comp hf
  apply ContinuousLinearMap.ext
  intro φ
  change regular _ _ _ (TestFunction.monoCLM ℂ φ) = _
  rw [regular_apply _ hi,regular_apply _ (hi.mono_set i),extend_eq i]

theorem restrict_current (i : U ≤ V) (hu : Potential V u) :
    restrict i (current V u) = current U u := by
  rw [current,current,hessianCurrent,hessianCurrent,map_smul,restriction_commutes,
    restriction_commutes,restrict,TensorProduct.map_tmul,LinearMap.id_apply,
    restrict_regular i hu.integrable]

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
