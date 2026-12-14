module

public import ANNS.ChapterI.BundleKernelCurrents

/-! # The linear space of locally L1 dual-density kernels

Compatibility is the ordinary pointwise dual-frame and Jacobian law. Local
integrability and compatibility define a complex submodule, and integration
gives a complex linear map into the actual bundle-section strong dual.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open Set Function Filter Topology TopologicalSpace Bundle MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

def integrableKernels : Submodule ℂ (C.Index → E → ((Fin r → ℂ) →L[ℂ] ℂ)) where
  carrier := {a | (∀ j,LocallyIntegrableOn (a j) (C.chart j).target μ) ∧ C.DensityKernelCompatible a}
  zero_mem' := by
    refine ⟨fun _ ↦ (integrable_zero E ((Fin r → ℂ) →L[ℂ] ℂ) μ).locallyIntegrable.locallyIntegrableOn _,?_⟩
    intro j k y hy v
    simp only [Pi.zero_apply,zero_apply,smul_zero]
  add_mem' := by
    intro a b ha hb
    refine ⟨fun j ↦ (ha.1 j).add (hb.1 j),?_⟩
    intro j k y hy v
    change a j y _+b j y _=_ • (a k _ v+b k _ v)
    rw [ha.2 j k y hy v,hb.2 j k y hy v,smul_add]
  smul_mem' := by
    intro z a ha
    refine ⟨fun j ↦ (ha.1 j).smul z,?_⟩
    intro j k y hy v
    change z • a j y _=_ • (z • a k _ v)
    rw [ha.2 j k y hy v,smul_comm]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Measure.IsAddHaarMeasure μ] (O : OrientedAtlasIntegral.OrientedCover C.chart)

def kernelCurrentLinear (K : CompactExhaustion M) :
    C.integrableKernels μ →ₗ[ℂ] StrongDual ℂ (C.TestSpace K) where
  toFun a := C.kernelCurrent a.val μ a.property.1 a.property.2 O K
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro f
    change OrientedAtlasIntegral.integral C.chart μ O (C.sectionCarrier f)
      (C.kernelValue a.val f.val+C.kernelValue b.val f.val)=_
    exact OrientedAtlasIntegral.integral_add C.chart μ O (C.sectionCarrier f) _ _
      (C.kernelValue_locallyIntegrable a.val μ a.property.1 f.val)
      (C.kernelValue_locallyIntegrable b.val μ b.property.1 f.val)
  map_smul' z a := by
    apply ContinuousLinearMap.ext
    intro f
    change OrientedAtlasIntegral.integral C.chart μ O (C.sectionCarrier f)
      (z • C.kernelValue a.val f.val)=_
    exact OrientedAtlasIntegral.integral_smul C.chart μ O (C.sectionCarrier f) _ z

theorem kernelCurrentLinear_apply (K : CompactExhaustion M) (a : C.integrableKernels μ) :
    C.kernelCurrentLinear μ O K a=C.kernelCurrent a.val μ a.property.1 a.property.2 O K := rfl

end ANNS.SmoothBundle.CoordinateCover
