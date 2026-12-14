module

public import ANNS.ChapterI.BundleWeightedIntegral

/-! # Global regular currents on the actual LF space of smooth bundle sections

Locally L1 dual-density kernels define continuous complex linear functionals
on genuine compactly supported smooth sections. Finite smooth partitions,
support independence, linearity and LF continuity are all proved. The kernel
condition is only the ordinary coordinate transformation law of a dual density.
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
    (C : CoordinateCover (E := E) (r := r) B)
    (a : C.Index → E → ((Fin r → ℂ) →L[ℂ] ℂ))
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (ha : ∀ j,LocallyIntegrableOn (a j) (C.chart j).target μ)
    (hcompat : C.DensityKernelCompatible a) (O : OrientedAtlasIntegral.OrientedCover C.chart)

/-- For a fixed support bound the integral is continuous even on all smooth sections. -/
def fixedKernelIntegral (L : Compacts M) : C.compatible →L[ℂ] ℂ := by
  classical
  let P := OrientedAtlasIntegral.compactPartition C.chart O L
  exact ∑ i : P.Index,C.weightedKernelIntegral a μ ha (P.chart i) (P.weight i)
    (P.weight i).property.continuous (P.compact i) (P.subordinate i)

omit [Measure.IsAddHaarMeasure μ] in
theorem fixedKernelIntegral_apply (L : Compacts M) (f : C.compatible) :
    C.fixedKernelIntegral a μ ha O L f=
      OrientedAtlasIntegral.integral C.chart μ O L (C.kernelValue a f) := by
  simp only [fixedKernelIntegral,sum_apply,weightedKernelIntegral_apply]
  rfl

def sectionCarrier (f : C.compactSections) : Compacts M :=
  ⟨C.closedSupport f.val,(C.mem_compactSections_iff f.val).mp f.property⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [SigmaCompactSpace M]
    [MeasurableSpace E] [BorelSpace E] in
theorem sectionCarrier_supported (f : C.compactSections) :
    f.val ∈ C.supported (C.sectionCarrier f) :=
  (C.mem_supported_iff isClosed_closure f.val).mpr Subset.rfl

def kernelIntegralValue (f : C.compactSections) : ℂ :=
  OrientedAtlasIntegral.integral C.chart μ O (C.sectionCarrier f) (C.kernelValue a f.val)

include hcompat in
theorem kernelIntegralValue_eq (f : C.compactSections) (L : Compacts M)
    (hf : f.val ∈ C.supported L) :
    C.kernelIntegralValue a μ O f=C.fixedKernelIntegral a μ ha O L f.val := by
  rw [C.fixedKernelIntegral_apply]
  exact OrientedAtlasIntegral.integral_support_independent C.chart μ O _ L _
    (C.kernelValue_locallyIntegrable a μ ha f.val)
    (C.kernelValue_supported a f.val (C.sectionCarrier_supported f))
    (C.kernelValue_supported a f.val hf) (C.kernelValue_compatible a hcompat f.val)

def kernelIntegralLM : C.compactSections →ₗ[ℂ] ℂ where
  toFun := C.kernelIntegralValue a μ O
  map_add' f g := by
    let L := C.sectionCarrier f ⊔ C.sectionCarrier g
    have hf : f.val ∈ C.supported L := fun x hx ↦
      C.sectionCarrier_supported f x (fun h ↦ hx (Or.inl h))
    have hg : g.val ∈ C.supported L := fun x hx ↦
      C.sectionCarrier_supported g x (fun h ↦ hx (Or.inr h))
    rw [C.kernelIntegralValue_eq a μ ha hcompat O (f+g) L ((C.supported L).add_mem hf hg),
      C.kernelIntegralValue_eq a μ ha hcompat O f L hf,
      C.kernelIntegralValue_eq a μ ha hcompat O g L hg]
    exact (C.fixedKernelIntegral a μ ha O L).map_add f.val g.val
  map_smul' z f := by
    have hf := C.sectionCarrier_supported f
    rw [C.kernelIntegralValue_eq a μ ha hcompat O (z • f) (C.sectionCarrier f)
        ((C.supported (C.sectionCarrier f)).smul_mem z hf),
      C.kernelIntegralValue_eq a μ ha hcompat O f (C.sectionCarrier f) hf]
    exact (C.fixedKernelIntegral a μ ha O (C.sectionCarrier f)).map_smul z f.val

/-- The global functional is continuous for the constructed bundle LF topology. -/
def kernelCurrent (K : CompactExhaustion M) : StrongDual ℂ (C.TestSpace K) where
  toLinearMap := C.kernelIntegralLM a μ ha hcompat O
  cont := by
    apply (C.testSpace_continuous_iff K (C.kernelIntegralLM a μ ha hcompat O)).mpr
    intro n
    have hc := (C.fixedKernelIntegral a μ ha O ⟨K n,K.isCompact n⟩).continuous.comp
      (C.supported (K n)).subtypeL.continuous
    apply hc.congr
    intro f
    exact (C.kernelIntegralValue_eq a μ ha hcompat O (C.stageInclusion K n f)
      ⟨K n,K.isCompact n⟩ f.property).symm

theorem kernelCurrent_apply (K : CompactExhaustion M) (f : C.TestSpace K)
    (L : Compacts M) (hf : f.val ∈ C.supported L) :
    C.kernelCurrent a μ ha hcompat O K f=
      OrientedAtlasIntegral.integral C.chart μ O L (C.kernelValue a f.val) := by
  change C.kernelIntegralValue a μ O f=_
  rw [C.kernelIntegralValue_eq a μ ha hcompat O f L hf,C.fixedKernelIntegral_apply]

theorem kernelCurrent_change_exhaustion (K L : CompactExhaustion M) (f : C.TestSpace K) :
    C.kernelCurrent a μ ha hcompat O L (C.changeExhaustion K L f)=
      C.kernelCurrent a μ ha hcompat O K f := rfl

theorem kernelCurrent_congr_ae
    (b : C.Index → E → ((Fin r → ℂ) →L[ℂ] ℂ))
    (hb : ∀ j,LocallyIntegrableOn (b j) (C.chart j).target μ)
    (hbcompat : C.DensityKernelCompatible b)
    (hab : ∀ j,a j =ᵐ[μ.restrict (C.chart j).target] b j) (K : CompactExhaustion M) :
    C.kernelCurrent a μ ha hcompat O K=C.kernelCurrent b μ hb hbcompat O K := by
  apply ContinuousLinearMap.ext
  intro f
  change OrientedAtlasIntegral.integral C.chart μ O (C.sectionCarrier f) (C.kernelValue a f.val)=
    OrientedAtlasIntegral.integral C.chart μ O (C.sectionCarrier f) (C.kernelValue b f.val)
  apply OrientedAtlasIntegral.integral_congr_ae
  intro j
  filter_upwards [hab j] with y hy
  change a j y (C.coordinateValue f.val j y)=b j y (C.coordinateValue f.val j y)
  rw [hy]

end ANNS.SmoothBundle.CoordinateCover
