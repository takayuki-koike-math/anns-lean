module

public import ANNS.ChapterI.BundleKernelAlgebra
public import ANNS.ChapterI.BundleKernelSeparation
public import ANNS.Foundations

/-! # The global a.e. quotient of locally L1 bundle dual densities

The null submodule is defined by coordinatewise a.e. vanishing, independently
of integration. Its quotient maps linearly and injectively into the actual
strong dual of compactly supported smooth bundle sections.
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

local instance : AddCommGroup (C.integrableKernels μ) := inferInstance

def aeZeroKernels : Submodule ℂ (C.integrableKernels μ) where
  carrier := {a | ∀ j,a.val j =ᵐ[μ.restrict (C.chart j).target] 0}
  zero_mem' := fun _ ↦ ae_eq_rfl
  add_mem' := by
    intro a b ha hb j
    filter_upwards [ha j,hb j] with y hay hby
    change a.val j y+b.val j y=0
    simp only [hay,hby,Pi.zero_apply,zero_add]
  smul_mem' := by
    intro z a ha j
    filter_upwards [ha j] with y hay
    change z • a.val j y=0
    rw [hay]
    ext v
    change z • (0 : ℂ)=0
    exact smul_zero z

abbrev KernelClasses := C.integrableKernels μ ⧸ C.aeZeroKernels μ

def kernelClassMk : C.integrableKernels μ →ₗ[ℂ] C.KernelClasses μ := (C.aeZeroKernels μ).mkQ

omit [BorelSpace E] in
theorem kernelClassMk_eq_iff (a b : C.integrableKernels μ) :
    C.kernelClassMk μ a=C.kernelClassMk μ b ↔
      ∀ j,a.val j =ᵐ[μ.restrict (C.chart j).target] b.val j := by
  change Submodule.Quotient.mk a=Submodule.Quotient.mk b ↔ _
  rw [Submodule.Quotient.eq]
  change (∀ j,(fun y ↦ a.val j y-b.val j y) =ᵐ[μ.restrict (C.chart j).target] 0) ↔ _
  constructor
  · intro h j
    filter_upwards [h j] with y hy
    exact sub_eq_zero.mp hy
  · intro h j
    filter_upwards [h j] with y hy
    exact sub_eq_zero.mpr hy

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Measure.IsAddHaarMeasure μ] (O : OrientedAtlasIntegral.OrientedCover C.chart)

def kernelClassCurrent (K : CompactExhaustion M) :
    C.KernelClasses μ →ₗ[ℂ] StrongDual ℂ (C.TestSpace K) :=
  (C.aeZeroKernels μ).liftQ (C.kernelCurrentLinear μ O K) (by
    intro a ha
    change C.kernelCurrentLinear μ O K a=0
    rw [← map_zero (C.kernelCurrentLinear μ O K)]
    exact C.kernelCurrent_congr_ae a.val μ a.property.1 a.property.2 O
      (0 : C.integrableKernels μ).val (0 : C.integrableKernels μ).property.1
      (0 : C.integrableKernels μ).property.2 ha K)

theorem kernelClassCurrent_mk (K : CompactExhaustion M) (a : C.integrableKernels μ) :
    C.kernelClassCurrent μ O K (C.kernelClassMk μ a)=C.kernelCurrentLinear μ O K a := rfl

variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]

theorem kernelCurrentLinear_eq_iff_ae (K : CompactExhaustion M) (a b : C.integrableKernels μ) :
    C.kernelCurrentLinear μ O K a=C.kernelCurrentLinear μ O K b ↔
      ∀ j,a.val j =ᵐ[μ.restrict (C.chart j).target] b.val j := by
  constructor
  · intro h j
    have hz : C.kernelCurrentLinear μ O K (a-b)=0 := by
      rw [(C.kernelCurrentLinear μ O K).map_sub,h,sub_self]
    have he := C.kernelCurrent_ae_zero_of_eq_zero (a-b).val μ (a-b).property.1
      (a-b).property.2 O K hz j
    filter_upwards [he] with y hy
    exact sub_eq_zero.mp hy
  · intro h
    exact C.kernelCurrent_congr_ae a.val μ a.property.1 a.property.2 O
      b.val b.property.1 b.property.2 h K

theorem kernelCurrent_eq_iff_ae (K : CompactExhaustion M)
    (a b : C.Index → E → ((Fin r → ℂ) →L[ℂ] ℂ))
    (ha : ∀ j,LocallyIntegrableOn (a j) (C.chart j).target μ)
    (hb : ∀ j,LocallyIntegrableOn (b j) (C.chart j).target μ)
    (hca : C.DensityKernelCompatible a) (hcb : C.DensityKernelCompatible b) :
    C.kernelCurrent a μ ha hca O K=C.kernelCurrent b μ hb hcb O K ↔
      ∀ j,a j =ᵐ[μ.restrict (C.chart j).target] b j :=
  C.kernelCurrentLinear_eq_iff_ae μ O K ⟨a,ha,hca⟩ ⟨b,hb,hcb⟩

theorem kernelClassCurrent_injective (K : CompactExhaustion M) :
    Injective (C.kernelClassCurrent μ O K) := by
  intro a b
  induction a using Submodule.Quotient.induction_on with | H a =>
  induction b using Submodule.Quotient.induction_on with | H b =>
  intro h
  exact (C.kernelClassMk_eq_iff μ a b).mpr ((C.kernelCurrentLinear_eq_iff_ae μ O K a b).mp h)

end ANNS.SmoothBundle.CoordinateCover
