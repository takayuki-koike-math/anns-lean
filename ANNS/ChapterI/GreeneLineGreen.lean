module

public import ANNS.ChapterI.GreeneLinePair

/-! # Testing the Hodge Laplacian against real compactly supported functions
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
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

def laplace : Hodge.Operator A 0 0 2 :=
  Hodge.laplacian (geometry A) (connection A) 0

theorem weak (hμ : IsRiemannianVolume n μ)
    (hf : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f) (hg : Beltrami.Test n univ g) :
    (∫ x,g x • value A ((laplace A).map (realForm A hf)) x ∂μ) =
      ∫ x,g x • (Beltrami.lap n f x : ℂ) ∂μ := by
  let u := realForm A hf
  let v := realForm A hg.smooth
  let D := Hodge.derivative A (connection A) 0
  let G := geometry A
  have h : G.pair μ ((laplace A).map u) v = G.pair μ (D.map u) (D.map v) :=
    Hodge.upper_energy G (connection A) hμ u v (.inr (real_test A hg))
  have he : G.pair μ (D.map u) (D.map v) = Complex.ofReal (∫ x,Beltrami.energy n f g x ∂μ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall (paired_derivatives A hf hg.smooth))
  have hv : G.pair μ v ((laplace A).map u) =
      ∫ x,g x • value A ((laplace A).map u) x ∂μ := by
    change (∫ x,(A.formCover (Fin 0)).pointPair ((geometry A).metric 0) (realForm A hg.smooth)
      ((laplace A).map u) x ∂μ) = _
    apply integral_congr_ae
    refine Eventually.of_forall fun x ↦ ?_
    dsimp only
    rw [zero_pair,value_real,Complex.conj_ofReal,Complex.real_smul,mul_comm]
  change (∫ x,g x • value A ((laplace A).map u) x ∂μ) = _
  rw [← hv,← G.pair_swap,h,he,Complex.conj_ofReal,← Beltrami.green hμ isOpen_univ
    hf.contMDiffOn hg,← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only
    rw [Complex.real_smul,Complex.ofReal_mul,mul_comm])


end FlatLine

end ANNS.GreeneWu
