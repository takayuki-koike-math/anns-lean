module

public import ANNS.ChapterI.EllipticPairSeparation
public import ANNS.ChapterI.SobolevMetricHilbert

/-! # ANNS I.8.63 — the L² completion of all smooth compactly supported sections

The pre-Hilbert space is a type copy. The original LF topology on the test space is unchanged.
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

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)
open scoped ComplexConjugate
variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
variable [T2Space M] [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

def TestPreHilbert (_g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)
    (_μ : Measure M) : Type _ := C.compactSections

instance : AddCommGroup (C.TestPreHilbert g μ) := inferInstanceAs (AddCommGroup C.compactSections)
instance : Module ℂ (C.TestPreHilbert g μ) := inferInstanceAs (Module ℂ C.compactSections)

def testPreEquiv : C.compactSections ≃ₗ[ℂ] C.TestPreHilbert g μ := LinearEquiv.refl ℂ _

instance testInnerCore : InnerProductSpace.Core ℂ (C.TestPreHilbert g μ) where
  inner s t := C.paired g μ (C.testPreEquiv g μ |>.symm s).val (C.testPreEquiv g μ |>.symm t).val
  conj_inner_symm s t := C.paired_swap g μ _ _
  re_inner_nonneg s := C.paired_nonneg g μ (testOn_univ.mpr ((C.testPreEquiv g μ).symm s).property)
  add_left s t v := C.paired_add g μ
    (.inl (testOn_univ.mpr ((C.testPreEquiv g μ).symm s).property))
    (.inl (testOn_univ.mpr ((C.testPreEquiv g μ).symm t).property))
  smul_left s t c := by
    let a := (C.testPreEquiv g μ).symm s
    let b := (C.testPreEquiv g μ).symm t
    have he (x) : C.pointPair g (c • a.val) b.val x = conj c * C.pointPair g a.val b.val x := by
      change (g.form x).inner (C.globalEvaluation x (c • a.val)) _ = _
      rw [map_smul,(g.form x).smul_left]
      rfl
    change C.paired g μ (c • a.val) b.val = conj c * C.paired g μ a.val b.val
    simp only [paired,he,integral_const_mul]
  definite s hs := by
    let a := (C.testPreEquiv g μ).symm s
    have hz : a.val = 0 := (C.paired_self_zero g μ (testOn_univ.mpr a.property)).mp
      (congrArg Complex.re hs)
    exact (C.testPreEquiv g μ).symm.injective
      ((show a = 0 from Subtype.ext hz).trans (map_zero _).symm)

instance : NormedAddCommGroup (C.TestPreHilbert g μ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

instance : InnerProductSpace ℂ (C.TestPreHilbert g μ) :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (C.TestPreHilbert g μ))

abbrev TestL2 := UniformSpace.Completion (C.TestPreHilbert g μ)

def testInclusion : C.compactSections →ₗ[ℂ] C.TestL2 g μ :=
  (UniformSpace.Completion.toComplₗᵢ : C.TestPreHilbert g μ →ₗᵢ[ℂ] C.TestL2 g μ).toLinearMap.comp
    (C.testPreEquiv g μ).toLinearMap

theorem testInclusion_inner (s t : C.compactSections) :
    inner ℂ (C.testInclusion g μ s) (C.testInclusion g μ t) = C.paired g μ s.val t.val :=
  UniformSpace.Completion.inner_coe _ _

theorem testInclusion_injective : Injective (C.testInclusion g μ) :=
  (UniformSpace.Completion.coe_injective (C.TestPreHilbert g μ)).comp (C.testPreEquiv g μ).injective

theorem testInclusion_dense : DenseRange (C.testInclusion g μ) :=
  UniformSpace.Completion.denseRange_coe.comp (C.testPreEquiv g μ).surjective.denseRange
    (UniformSpace.Completion.continuous_coe (C.TestPreHilbert g μ))

end ANNS.SmoothBundle.CoordinateCover
