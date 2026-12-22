module

public import ANNS.ChapterIII.DominatedHessian
public import ANNS.ChapterIII.RegularWedge

/-! # ANNS III.2.104. Continuous coefficient matrices give order-zero test bounds after shrinking -/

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


open LelongNumber
variable {S T : CoeffCurrent Ω}

open Strict
variable {B : ℝ} {A : Fin n → Fin n → H n → ℂ}


variable {a : H n → Matrix (Fin n) (Fin n) ℂ}

def ContinuousEntries (Ω : Opens (H n)) (a : H n → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j,ContinuousOn (fun z ↦ a z i j) Ω

def densityCurrent (Ω : Opens (H n)) (a : H n → Matrix (Fin n) (Fin n) ℂ) :=
  matrixCurrent singleRow (regularMatrix MeasureTheory.volume Ω a)

theorem density_restrict (hi : U ≤ Ω) (ha : ContinuousEntries Ω a) :
    restrict hi (densityCurrent Ω a) = densityCurrent U a := by
  have hh (i j) : restrictScalar hi (regularMatrix MeasureTheory.volume Ω a i j) =
      regularMatrix MeasureTheory.volume U a i j := by
    have hc := (ha i j).locallyIntegrableOn (μ := MeasureTheory.volume) Ω.isOpen.measurableSet
    apply ContinuousLinearMap.ext
    intro φ
    change regular _ Ω (fun z ↦ a z i j) (TestFunction.monoCLM ℂ φ) =
      regular _ U (fun z ↦ a z i j) φ
    rw [regular_apply _ hc,regular_apply _ (hc.mono_set hi),extend_eq hi]
  simp only [densityCurrent,matrixCurrent,map_sum,restrict,TensorProduct.map_tmul,
    LinearMap.id_apply,hh]

theorem density_dominated (ha : ContinuousEntries Ω a)
    (hB : 0 < B) (hb : ∀ z ∈ Ω,∀ i j, ‖a z i j‖ ≤ B) :
    DominatedEntries (densityCurrent Ω a) := by
  refine ⟨_,rfl,B,hB,?_⟩
  intro i j ψ hp
  have hc := (ha i j).locallyIntegrableOn (μ := MeasureTheory.volume) Ω.isOpen.measurableSet
  rw [regularMatrix,Matrix.of_apply,regular_apply _ hc,← integral_const_mul]
  apply norm_integral_le_of_norm_le
    ((ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).const_mul B)
  filter_upwards with z
  change ‖a z i j * (ψ z : ℂ)‖ ≤ B * ψ z
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hp z)]
  by_cases hz : z ∈ Ω
  · exact mul_le_mul_of_nonneg_right (hb z hz i j) (hp z)
  rw [ψ.zero_on_compl hz,Pi.zero_apply,mul_zero,mul_zero]

end ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent
