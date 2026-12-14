module

public import ANNS.ChapterI.BundleLocalizedIntegrals
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Global regular bundle currents separate their locally L1 kernels

The vector-valued fundamental lemma is applied in each chart. Testing the
integral against every fiber vector commutes with the Bochner integral, and
each such test is realized by an actual compactly supported smooth section.
No uniqueness or local-to-global injectivity assumption is used.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Set Function Filter Topology TopologicalSpace Bundle MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (C : CoordinateCover (E := E) (r := r) B)
    (a : C.Index → E → ((Fin r → ℂ) →L[ℂ] ℂ))
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (ha : ∀ j,LocallyIntegrableOn (a j) (C.chart j).target μ)
    (hcompat : C.DensityKernelCompatible a) (O : OrientedAtlasIntegral.OrientedCover C.chart)

theorem kernelCurrent_ae_zero_of_eq_zero (K : CompactExhaustion M)
    (hT : C.kernelCurrent a μ ha hcompat O K=0) (j : C.Index) :
    a j =ᵐ[μ.restrict (C.chart j).target] 0 := by
  change ∀ᵐ y ∂μ.restrict (C.chart j).target,a j y=0
  rw [ae_restrict_iff' (C.chart j).open_target.measurableSet]
  apply (C.chart j).open_target.ae_eq_zero_of_integral_contDiff_smul_eq_zero (ha j)
  intro g hg hgs hgU
  let ψ : TestFunction ⟨(C.chart j).target,(C.chart j).open_target⟩ ℝ ⊤ := ⟨g,hg,hgs,hgU⟩
  have hi : Integrable (fun y ↦ g y • a j y) μ := ψ.integrable_smul (ha j)
  apply ContinuousLinearMap.ext
  intro v
  let φ : E → Fin r → ℂ := fun y ↦ g y • v
  have hφ : ContDiff ℝ ∞ φ := hg.smul contDiff_const
  have hφs : HasCompactSupport φ := hgs.smul_right
  have hφU : tsupport φ ⊆ (C.chart j).target :=
    (tsupport_smul_subset_left g (fun _ ↦ v)).trans hgU
  have hh := congrArg (fun T : StrongDual ℂ (C.TestSpace K) ↦
    T (C.localizedTest j φ hφ hφs hφU)) hT
  rw [C.kernelCurrent_localizedTest_integral a μ ha hcompat O K j φ hφ hφs hφU] at hh
  have hcomm := ((ContinuousLinearMap.apply ℂ ℂ v).restrictScalars ℝ).integral_comp_comm hi
  change ((ContinuousLinearMap.apply ℂ ℂ v).restrictScalars ℝ)
    (∫ y,g y • a j y ∂μ)=0
  rw [← hcomm]
  convert hh using 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun y ↦ by
    change g y • a j y v=a j y (g y • v)
    exact ((a j y).map_smul_of_tower (g y) v).symm)

end ANNS.SmoothBundle.CoordinateCover
