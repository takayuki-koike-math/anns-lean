module

public import ANNS.ChapterIII.ScaleDistributions
public import ANNS.ChapterIII.DolbeaultGrothendieckCharts
public import ANNS.ChapterIII.DensitiesLinear

/-! # ANNS III.2.114. The faithful regular distribution of a smooth coefficient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open MeasureCoefficients Plurisubharmonic.PotentialCurrent

theorem coefficient_integrable (a : Scalar Ω) :
    LocallyIntegrableOn a.val Ω volume :=
  a.property.1.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet

def smoothDistr (Ω : Opens (H n)) : Scalar Ω →ₗ[ℂ] Current Ω where
  toFun a := regular volume Ω a.val
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro φ
    change regular volume Ω (a+b).val φ = regular volume Ω a.val φ + regular volume Ω b.val φ
    rw [regular_apply _ (coefficient_integrable (a+b)),regular_apply _ (coefficient_integrable a),
      regular_apply _ (coefficient_integrable b)]
    simp only [Submodule.coe_add,Pi.add_apply,add_mul]
    exact integral_add (regular_integrable _ (coefficient_integrable a) φ)
      (regular_integrable _ (coefficient_integrable b) φ)
  map_smul' c a := by
    apply ContinuousLinearMap.ext
    intro φ
    change regular volume Ω (c • a).val φ = c • regular volume Ω a.val φ
    rw [regular_apply _ (coefficient_integrable (c • a)),
      regular_apply _ (coefficient_integrable _)]
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mul_assoc,
      integral_const_mul]

theorem smoothDistr_apply (a : Scalar Ω) (φ : Test Ω) :
    smoothDistr Ω a φ = ∫ z,a.val z * φ z :=
  regular_apply _ (coefficient_integrable a) φ

theorem smoothDistr_injective (Ω : Opens (H n)) : Injective (smoothDistr Ω) := by
  intro a b he
  have ea : Represents Ω volume (smoothDistr Ω a) a.val :=
    ⟨coefficient_integrable _,smoothDistr_apply a⟩
  have eb : Represents Ω volume (smoothDistr Ω b) b.val :=
    ⟨coefficient_integrable _,smoothDistr_apply b⟩
  rw [he] at ea
  apply scalar_ext
  exact Measure.eqOn_of_ae_eq (ea.unique eb) a.property.1.continuousOn b.property.1.continuousOn
    (by rw [Ω.isOpen.interior_eq]; exact subset_closure)

theorem smoothDistr_restrict (h : V ≤ Ω) (a : Scalar Ω) :
    restrictScalar h (smoothDistr Ω a) = smoothDistr V (regionMap h a) := by
  apply ContinuousLinearMap.ext
  intro φ
  change smoothDistr Ω a (TestFunction.monoCLM ℂ φ) = _
  rw [smoothDistr_apply,smoothDistr_apply,extend_eq h]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ V
  · rw [(regionMap_eq h a hz).self_of_nhds]
  simp [φ.zero_on_compl hz]

theorem smoothDistr_mul (a b : Scalar Ω) :
    smoothDistr Ω (byScalar a b) = scaleDistr a (smoothDistr Ω b) := by
  apply ContinuousLinearMap.ext
  intro φ
  change _ = smoothDistr Ω b (scaleTest a φ)
  rw [smoothDistr_apply,smoothDistr_apply]
  simp only [byScalar_apply,scaleTest_apply,mul_assoc,mul_left_comm]

end ANNS.ChapterIII.LocalDolbeault
