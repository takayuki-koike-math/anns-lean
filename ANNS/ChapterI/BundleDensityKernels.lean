module

public import ANNS.ChapterI.BundleChartCompactValues
public import ANNS.ChapterI.OrientedAtlasChanges
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Locally integrable dual-density kernels on actual smooth bundles

A kernel is a dual fiber coefficient times an oriented top density. Its
overlap condition is the ordinary dual-bundle/Jacobian transformation law.
Pairing it with an actual smooth section gives compatible locally L1 scalar
coefficients; compatibility and local integrability are proved here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open Set Function Filter Topology TopologicalSpace Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)
    (a : C.Index → E → ((Fin r → ℂ) →L[ℂ] ℂ))

def DensityKernelCompatible : Prop :=
  ∀ j k y,y ∈ (C.mixedTransition C j k).source → ∀ v : Fin r → ℂ,
    a j y ((C.trivialization k).coordChangeL ℂ (C.trivialization j) ((C.chart j).symm y) v)=
      (fderiv ℝ (C.mixedTransition C j k) y).det • a k (C.mixedTransition C j k y) v

def kernelValue (f : C.compatible) (j : C.Index) (y : E) : ℂ :=
  a j y (C.coordinateValue f j y)

theorem kernelValue_add (f g : C.compatible) :
    C.kernelValue a (f+g)=C.kernelValue a f+C.kernelValue a g := by
  ext j y
  exact (a j y).map_add _ _

theorem kernelValue_smul (z : ℂ) (f : C.compatible) :
    C.kernelValue a (z • f)=z • C.kernelValue a f := by
  ext j y
  exact (a j y).map_smul z _

theorem kernelValue_compatible (ha : C.DensityKernelCompatible a) (f : C.compatible) :
    OrientedAtlasIntegral.Compatible C.chart (C.kernelValue a f) := by
  intro j k y hy
  change a j y (C.coordinateValue f j y)=_
  rw [C.coordinateValue_transition f j k hy]
  exact ha j k y hy _

theorem kernelValue_supported {K : Set M} (f : C.compatible) (hf : f ∈ C.supported K) :
    OrientedAtlasIntegral.Supported C.chart K (C.kernelValue a f) := by
  intro j y hy hx
  change a j y (C.coordinateValue f j y)=0
  rw [C.coordinateValue_zero_of_supported f hf j hy hx,map_zero]

variable [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

theorem kernelValue_locallyIntegrable
    (ha : ∀ j,LocallyIntegrableOn (a j) (C.chart j).target μ) (f : C.compatible) (j : C.Index) :
    LocallyIntegrableOn (C.kernelValue a f j) (C.chart j).target μ := by
  rw [locallyIntegrableOn_iff (C.chart j).open_target.isLocallyClosed]
  intro K hKU hK
  have haK : MemLp (a j) 1 (μ.restrict K) :=
    memLp_one_iff_integrable.mpr ((ha j).integrableOn_compact_subset hKU hK)
  have hf := (C.coordinateValue_smooth f j).continuousOn.mono hKU
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hf
  have hfK : MemLp (C.coordinateValue f j) ∞ (μ.restrict K) := memLp_top_of_bound
    (hf.aestronglyMeasurable hK.measurableSet) D (ae_restrict_of_forall_mem hK.measurableSet hD)
  exact memLp_one_iff_integrable.mp ((ContinuousLinearMap.apply ℂ ℂ).memLp_of_bilin 1 hfK haK)

end ANNS.SmoothBundle.CoordinateCover
