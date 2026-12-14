module

public import ANNS.ChapterI.GreeneLineLaplacian

/-! # The full degree-zero Hodge operator as the complexification of Laplace–Beltrami
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace FlatLine
open Module ExteriorSymbol ScalarLineForms ManifoldSimplexCurrents
open scoped ComplexConjugate
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a x : M} {p : ℕ} {U K : Set M} {f g : M → ℝ} {y : Chart n}

open ManifoldExteriorDerivative
attribute [local instance] Hodge.modelGroup Hodge.modelReal Hodge.modelComplex
  Hodge.oneGroup Hodge.oneReal Hodge.oneComplex Hodge.altGroup Hodge.altNorm Hodge.altComplex
variable (A : Centers n M)
open ManifoldZeroCohomology
variable {F G : M → ℂ}

def evaluation (x : M) : BundleConnection.Forms A 0 →ₗ[ℂ] ℂ where
  toFun u := value A u x
  map_add' u v := by
    change scalar n 0 x ((A.formCover (Fin 0)).globalEvaluation x (u+v)) _ = _
    rw [map_add,map_add]
    rfl
  map_smul' a u := by
    change scalar n 0 x ((A.formCover (Fin 0)).globalEvaluation x (a • u)) _ = _
    rw [map_smul,map_smul]
    rfl

theorem real_imag (hF : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ,ℂ) ∞ F) :
    ofFunction A hF = realForm A (Complex.reCLM.contMDiff.comp hF) +
      Complex.I • realForm A (Complex.imCLM.contMDiff.comp hF) := by
  apply value_injective A
  funext x
  rw [value_ofFunction]
  change F x = evaluation A x (_+_)
  rw [map_add,map_smul]
  exact (Complex.re_add_im (F x)).symm.trans (by
    simp only [smul_eq_mul]
    change _ = value A _ x + Complex.I * value A _ x
    rw [value_real,value_real,mul_comm Complex.I]
    rfl)

variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [SigmaCompactSpace M] [T2Space M]
    [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

theorem laplace_complex (hF : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ,ℂ) ∞ F) (x : M) :
    value A ((laplace A).map (ofFunction A hF)) x =
      (Beltrami.lap n (fun z ↦ (F z).re) x : ℂ) +
        Complex.I * (Beltrami.lap n (fun z ↦ (F z).im) x : ℂ) := by
  rw [real_imag A hF,map_add,map_smul]
  change evaluation A x (_+_) = _
  rw [map_add,map_smul,smul_eq_mul]
  unfold evaluation
  simp only [LinearMap.coe_mk,AddHom.coe_mk,laplace_value]
  rfl


end FlatLine

end ANNS.GreeneWu
