module

public import ANNS.ChapterI.GreeneLineDifferential

/-! # Real-valued zero-forms, their compact supports and covariant derivatives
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

def realForm (hf : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f) : BundleConnection.Forms A 0 :=
  ofFunction A (Complex.ofRealCLM.contMDiff.comp hf)

theorem value_real (hf : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f) (x : M) :
    value A (realForm A hf) x = (f x : ℂ) := value_ofFunction A _ _

theorem real_test (h : Beltrami.Test n U f) :
    (A.formCover (Fin 0)).TestOn U (realForm A h.smooth) := by
  refine ⟨tsupport f,h.compact,h.support,?_⟩
  intro x hx
  apply (scalar n 0 x).injective
  rw [map_zero]
  change scalarForm A (ofFunction A (Complex.ofRealCLM.contMDiff.comp h.smooth)) x = 0
  rw [scalar_ofFunction]
  ext v
  have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
  exact Complex.ofReal_eq_zero.mpr h0

theorem d_real (hf : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f) (x : M)
    (v : Fin 1 → TangentSpace 𝓘(ℝ,Chart n) x) :
    scalarForm A ((Hodge.derivative A (connection A) 0).map (realForm A hf)) x v =
      Complex.ofReal (mfderiv 𝓘(ℝ,Chart n) 𝓘(ℝ) f x (v 0)) := by
  rw [realForm,d_function]
  have hm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ Complex.ofRealCLM := Complex.ofRealCLM.contMDiff
  have he := mfderiv_comp x (hm.mdifferentiable
    (by simp) (f x)) (hf.mdifferentiable (by simp) x)
  rw [mfderiv_eq_fderiv,Complex.ofRealCLM.fderiv] at he
  exact congrArg (fun L ↦ L (v 0)) he


end FlatLine

end ANNS.GreeneWu
