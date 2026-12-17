module

public import ANNS.ChapterIII.FormPullback
public import ANNS.ChapterIII.HolomorphicCoordinates

/-! # ANNS III.1.8–9. Normal coordinates with equality of the actual pulled-back forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.NormalCoordinates

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {a : H n → Mat n} {x : H n}

def affine (x : H n) (U : Mat n) (z : H n) : H n := x + U *ᵥ z

@[simp] theorem affine_at_zero (x : H n) (U : Mat n) : affine x U 0 = x := by simp [affine]

theorem affine_deriv (x : H n) (U : Mat n) (z : H n) :
    HasFDerivAt (affine x U) U.toLin'.toContinuousLinearMap z :=
  U.toLin'.toContinuousLinearMap.hasFDerivAt.const_add x

theorem affine_jacobian (x : H n) (U : Mat n) (z : H n) : jacobian (affine x U) z = U := by
  rw [jacobian,(affine_deriv x U z).fderiv]
  exact LinearMap.toMatrix'_toLin' U

theorem formula_96 (hr : (a x).IsHermitian) :
    ∃ (U : unitaryGroup (Fin n) ℂ) (γ : Fin n → ℝ),
      (form a x).compContinuousLinearMap (fderiv ℝ (affine x U.val) 0) =
        form (fun _ ↦ diagonal (fun j ↦ (γ j : ℂ))) 0 ∧
      ((a x).PosDef → ∀ i, 0 < γ i) ∧ ((a x).PosSemidef → ∀ i, 0 ≤ γ i) := by
  obtain ⟨U,γ,he,hp,hs⟩ := lemma_1_8 hr
  refine ⟨U,γ,?_,hp,hs⟩
  have h := form_pull a (affine_deriv x U.val 0).differentiableAt
  rw [affine_at_zero] at h
  rw [← h]
  simp only [form,pullMetric,affine_at_zero,affine_jacobian,he]

def SmoothNormalChart (a : H n → Mat n) (F : H n → H n) : Prop :=
  Formula98 (pullMetric a F) ∧ ∃ U ∈ 𝓝 (0 : H n), IsOpen U ∧
    (∀ i j, ContDiffOn ℝ ∞ (fun z ↦ pullMetric a F z i j) U) ∧
    ∀ z ∈ U, form (pullMetric a F) z =
      (form a (F z)).compContinuousLinearMap (fderiv ℝ F z)

theorem lemma_1_9_pullback (ha : ∀ᶠ y in 𝓝 x, Smooth a y) (hr : RealNear a x)
    (hp : (a x).PosDef) :
    (∃ (L : H n ≃L[ℂ] H n) (B : Bilin n),
      SmoothNormalChart a (polynomial x L.toContinuousLinearMap B)) ↔
    extDeriv (form a) x = 0 := by
  rw [← lemma_1_9 ha.self_of_nhds hr hp]
  refine ⟨fun ⟨L,B,h⟩ ↦ ⟨L,B,h.1⟩,fun ⟨L,B,h⟩ ↦ ?_⟩
  obtain ⟨U,hu,ho,hs⟩ := smooth_near_pull (polynomial_zero x L.toContinuousLinearMap B)
    (polynomial_analytic ..) ha
  exact ⟨L,B,h,U,hu,ho,hs,fun z _ ↦ form_pull a (polynomial_analytic _ _ _ z).differentiableAt⟩

end ANNS.ChapterIII.NormalCoordinates
