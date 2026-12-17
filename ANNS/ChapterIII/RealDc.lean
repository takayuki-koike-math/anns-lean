module

public import ANNS.ChapterIII.BarDerivative
public import ANNS.ChapterIII.CurrentWeights

/-! # ANNS III.1.11. Reality of dᶜ on smooth forms and distributional forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

variable {Ω : Opens (H n)}

def barScalar (Ω : Opens (H n)) : Scalar Ω →ₗ⋆[ℂ] Scalar Ω where
  toFun f := ⟨fun y ↦ conj (f.val y), by
    exact ⟨Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn f.property.1,
      fun y hy ↦ by simp [f.property.2 y hy]⟩⟩
  map_add' f g := Subtype.ext (funext fun x ↦ map_add (starRingEnd ℂ) (f.val x) (g.val x))
  map_smul' a f := Subtype.ext (funext fun x ↦ map_mul (starRingEnd ℂ) a (f.val x))

theorem barScalar_direction (Ω : Opens (H n)) (v : H n) (f : Scalar Ω) :
    barScalar Ω (direction Ω v f) = direction Ω v (barScalar Ω f) := by
  apply scalar_ext
  intro x hx
  change conj ((direction Ω v f).val x) = _
  rw [(direction_eq _ _ hx).self_of_nhds,(direction_eq _ _ hx).self_of_nhds]
  have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (scalar_diff f hx).hasFDerivAt
  exact (congrArg (fun L : H n →L[ℝ] ℂ ↦ L v) h.fderiv).symm

def barDistribution (T : Current Ω) : Current Ω where
  toFun φ := conj (T (barTest φ))
  map_add' φ ψ := by
    have he : barTest (φ+ψ) = barTest φ + barTest ψ :=
      map_add (TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap) _ _
    rw [he,map_add,map_add]
  map_smul' c φ := by
    have h : barTest (c • φ) = conj c • barTest φ := by
      apply TestFunction.ext
      intro x
      exact map_mul (starRingEnd ℂ) c (φ x)
    simp only [h,map_smul,smul_eq_mul,map_mul,starRingEnd_self_apply,RingHom.id_apply]
  cont := Complex.continuous_conj.comp (T.continuous.comp
    (TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap).continuous)

def barCurrent (Ω : Opens (H n)) : Current Ω →ₗ⋆[ℂ] Current Ω where
  toFun := barDistribution
  map_add' T S := ContinuousLinearMap.ext fun φ ↦ map_add (starRingEnd ℂ) (T (barTest φ)) (S (barTest φ))
  map_smul' c T := ContinuousLinearMap.ext fun φ ↦ map_mul (starRingEnd ℂ) c (T (barTest φ))

theorem barCurrent_direction (Ω : Opens (H n)) (v : H n) (T : Current Ω) :
    barCurrent Ω (currentDirection Ω v T) = currentDirection Ω v (barCurrent Ω T) := by
  have h (φ : Test Ω) : testDirection Ω v (barTest φ) = barTest (testDirection Ω v φ) := by
    apply TestFunction.ext
    intro x
    rw [testDirection_eq,barTest_apply,testDirection_eq]
    have hd := (φ.contDiff.differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun L : H n →L[ℝ] ℂ ↦ L v)
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hd).fderiv
  apply ContinuousLinearMap.ext
  intro φ
  rw [currentDirection_apply]
  change conj (currentDirection Ω v T (barTest φ)) = -conj (T (barTest (testDirection Ω v φ)))
  rw [currentDirection_apply,h,map_neg]

theorem dc_real {α : Field (Scalar Ω) n} (h : barField (barScalar Ω) α = α) :
    barField (barScalar Ω) (dc (direction Ω) α) = dc (direction Ω) α := by
  rw [barField_dc (barScalar_direction Ω),h]

theorem dc_current_real {T : Field (Current Ω) n} (h : barField (barCurrent Ω) T = T) :
    barField (barCurrent Ω) (dc (currentDirection Ω) T) = dc (currentDirection Ω) T := by
  rw [barField_dc (barCurrent_direction Ω),h]

end ANNS.ChapterIII.Bidegree
