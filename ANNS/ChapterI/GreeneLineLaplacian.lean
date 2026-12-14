module

public import ANNS.ChapterI.GreeneLineGreen

/-! # Laplace–Beltrami equals the Hodge Laplacian of the unit flat complex line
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
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

open ManifoldExteriorDerivative
attribute [local instance] Hodge.modelGroup Hodge.modelReal Hodge.modelComplex
  Hodge.oneGroup Hodge.oneReal Hodge.oneComplex Hodge.altGroup Hodge.altNorm Hodge.altComplex
variable (A : Centers n M)
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
open ManifoldZeroCohomology
variable {F G : M → ℂ}
variable [SigmaCompactSpace M] [T2Space M]
    [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

theorem lap_smooth (hf : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f) :
    ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ (Beltrami.lap n f) :=
  contMDiffOn_univ.mp (Beltrami.lap_smooth isOpen_univ hf.contMDiffOn)

/-- The scalar operator in divergence form agrees pointwise with d† d.
No compact support or integrability condition on the function itself. -/
theorem laplace_real (hf : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f) :
    (laplace A).map (realForm A hf) = realForm A (lap_smooth hf) := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ,hμ⟩ := Beltrami.volume_exists n M
  let := hμ.locallyFinite
  let := hμ.openPos
  apply value_injective A
  rw [funext (value_real A (lap_smooth hf))]
  have hl := (value_smooth A ((laplace A).map (realForm A hf))).continuous
  have hr := Complex.continuous_ofReal.comp (lap_smooth hf).continuous
  apply (Continuous.ae_eq_iff_eq μ hl hr).mp
  apply ae_eq_of_integral_contMDiff_smul_eq 𝓘(ℝ,Chart n) hl.locallyIntegrable hr.locallyIntegrable
  intro g hg hs
  exact weak A hμ hf ⟨hg,hs,subset_univ _⟩

theorem laplace_value (hf : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f) (x : M) :
    value A ((laplace A).map (realForm A hf)) x = (Beltrami.lap n f x : ℂ) := by
  rw [laplace_real,value_real]

theorem harmonic_iff (hf : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f) :
    (laplace A).map (realForm A hf) = 0 ↔ Beltrami.lap n f = 0 := by
  rw [← (value_injective A).eq_iff,funext (laplace_value A hf),funext (value_zero A)]
  simp only [funext_iff,Pi.zero_apply,Complex.ofReal_eq_zero]


end FlatLine

end ANNS.GreeneWu
