module

public import ANNS.ChapterI.BundleKernelCurrents

/-! # Cover independence of global regular bundle currents

The canonical LF isomorphism preserves the section. Actual transition maps
therefore turn the dual-density transformation law into the scalar Jacobian
law, and the proved global change-of-variables theorem identifies the currents.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open Set Function Filter Topology TopologicalSpace Bundle MeasureTheory
open scoped Manifold ContDiff

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (C D : CoordinateCover (E := E) (r := r) B)

theorem coordinateValue_changeCover (f : C.compatible) (j : C.Index) (k : D.Index) {y : E}
    (hy : y ∈ (C.mixedTransition D j k).source) :
    C.coordinateValue f j y=
      (D.trivialization k).coordChangeL ℂ (C.trivialization j) ((C.chart j).symm y)
        (D.coordinateValue (C.changeCover D f) k (C.mixedTransition D j k y)) := by
  have hj := C.source_subset j ((C.chart j).map_target hy.1)
  have hk : (C.chart j).symm y ∈ (D.trivialization k).baseSet := D.source_subset k hy.2
  change (fun i ↦ (f.val j i).val y)=_
  rw [← C.coordinate_glue f j hy.1]
  change _=(D.trivialization k).coordChangeL ℂ (C.trivialization j) ((C.chart j).symm y)
    (fun i ↦ ((C.changeCover D f).val k i).val (C.mixedTransition D j k y))
  rw [← D.coordinate_glue (C.changeCover D f) k ((C.mixedTransition D j k).mapsTo hy).1,
    C.changeCover_preserves_section D f,C.mixedTransition_inverse D j k hy,
    Trivialization.coordChangeL_apply (R := ℂ) _ _ ⟨hk,hj⟩,
    ← (D.trivialization k).symmₗ_apply (R := ℂ) hk,
    (D.trivialization k).symmₗ_linearMapAt hk]
  exact congrFun ((C.trivialization j).coe_linearMapAt_of_mem hj) _

variable (a : C.Index → E → ((Fin r → ℂ) →L[ℂ] ℂ))
    (b : D.Index → E → ((Fin r → ℂ) →L[ℂ] ℂ))

def MixedDensityKernelCompatible : Prop :=
  ∀ j k y,y ∈ (C.mixedTransition D j k).source → ∀ v : Fin r → ℂ,
    a j y ((D.trivialization k).coordChangeL ℂ (C.trivialization j) ((C.chart j).symm y) v)=
      (fderiv ℝ (C.mixedTransition D j k) y).det • b k (C.mixedTransition D j k y) v

theorem kernelValue_mixed (hab : C.MixedDensityKernelCompatible D a b) (f : C.compatible)
    (j : C.Index) (k : D.Index) {y : E} (hy : y ∈ (C.mixedTransition D j k).source) :
    C.kernelValue a f j y=(fderiv ℝ (C.mixedTransition D j k) y).det •
      D.kernelValue b (C.changeCover D f) k (C.mixedTransition D j k y) := by
  change a j y (C.coordinateValue f j y)=_
  rw [C.coordinateValue_changeCover D f j k hy]
  exact hab j k y hy _

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (ha : ∀ j,LocallyIntegrableOn (a j) (C.chart j).target μ)
    (hb : ∀ j,LocallyIntegrableOn (b j) (D.chart j).target μ)
    (hca : C.DensityKernelCompatible a) (hcb : D.DensityKernelCompatible b)
    (O : OrientedAtlasIntegral.OrientedCover C.chart) (P : OrientedAtlasIntegral.OrientedCover D.chart)

theorem kernelCurrent_change_cover (K L : CompactExhaustion M) (f : C.TestSpace K)
    (hab : C.MixedDensityKernelCompatible D a b)
    (hpos : ∀ j k y,y ∈ (C.mixedTransition D j k).source →
      0 < (fderiv ℝ (C.mixedTransition D j k) y).det) :
    C.kernelCurrent a μ ha hca O K f=
      D.kernelCurrent b μ hb hcb P L (C.testSpaceChangeCover D K L f) := by
  let S := C.sectionCarrier f
  have hf := C.sectionCarrier_supported f
  have hg : (C.testSpaceChangeCover D K L f).val ∈ D.supported S :=
    (C.changeCover_mem_supported D S f.val).mpr hf
  rw [C.kernelCurrent_apply a μ ha hca O K f S hf,
    D.kernelCurrent_apply b μ hb hcb P L _ S hg]
  apply OrientedAtlasIntegral.integral_change_cover μ C.chart D.chart O P S _ _
    (C.kernelValue_locallyIntegrable a μ ha f.val)
    (D.kernelValue_locallyIntegrable b μ hb (C.testSpaceChangeCover D K L f).val)
    (C.kernelValue_supported a f.val hf)
    (D.kernelValue_supported b _ hg) hpos
  exact fun j k _ hy ↦ C.kernelValue_mixed D a b hab f.val j k hy

end ANNS.SmoothBundle.CoordinateCover
