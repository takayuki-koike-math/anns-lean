module

public import ANNS.ChapterI.EllipticLocalDefect
public import ANNS.ChapterI.EllipticPairSeparation
public import ANNS.ChapterI.EllipticTestInduction
public import ANNS.ChapterI.EllipticVolumeSupport

/-! # ANNS I.8.63 — any vector perpendicular to the shifted elliptic range has a global smooth representative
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
variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} (hμ : IsRiemannianVolume n μ)
variable [T2Space M]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable (L : C.compactSections →ₗ[ℂ] ℂ) {m : ℕ} (Q : C.DifferentialOperator m)

include hμ in
omit [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)] in
theorem localPair_global
    (h : ∀ x : M,∃ (s : C.compatible) (U : Set M),IsOpen U ∧ x ∈ U ∧ C.LocalPair g L U s (μ := μ)) :
    ∃ s : C.compatible,∀ t : C.compactSections,L t = C.paired g μ s t.val := by
  let : IsLocallyFiniteMeasure μ := hμ.locallyFinite
  let : μ.IsOpenPosMeasure := hμ.openPos
  choose a V ho hv hp using h
  let b := fun x ↦ C.glue (a x) x
  have he (x y) (hy : y ∈ V x) : b y = C.glue (a x) y := by
    apply C.paired_separates g μ ((ho y).inter (ho x)) _ y ⟨hv y,hy⟩
    intro t ht
    let u : C.compactSections := ⟨t,testOn_univ.mp (ht.mono (subset_univ _))⟩
    exact (hp y u (ht.mono inter_subset_left)).symm.trans (hp x u (ht.mono inter_subset_right))
  let S : ContMDiffSection 𝓘(ℝ,Chart n) (Fin r → ℂ) ∞ B := ⟨b,by
    intro x
    apply (C.glue_contMDiff (a x) x).congr_of_eventuallyEq
    filter_upwards [(ho x).mem_nhds (hv x)] with y hy
    exact congrArg (fun v : B y ↦ (⟨y,v⟩ : TotalSpace (Fin r → ℂ) B)) (he x y hy)⟩
  let s := C.sectionFamily S
  have hs (y) : C.glue s y = b y := congrArg
    (fun z : ContMDiffSection 𝓘(ℝ,Chart n) (Fin r → ℂ) ∞ B ↦ z y) (C.glue_sectionFamily S)
  refine ⟨s,fun t ↦ ?_⟩
  let P := fun f : C.compatible ↦ ∀ h : f ∈ C.compactSections,L ⟨f,h⟩ = C.paired g μ s f
  suffices ht : P t.val from ht t.property
  apply C.test_induction P _ _ _ t.val (testOn_univ.mpr t.property)
  · intro _
    change L 0 = _
    rw [map_zero,← C.paired_swap,C.paired_zero,map_zero]
  · intro f u hf hu h1 h2 _
    let f' : C.compactSections := ⟨f,testOn_univ.mp hf⟩
    let u' : C.compactSections := ⟨u,testOn_univ.mp hu⟩
    change L (f'+u') = _
    rw [map_add,C.paired_add_right g μ (.inl hf) (.inl hu)]
    exact congrArg₂ (·+·) (h1 f'.property) (h2 u'.property)
  · intro x
    refine ⟨_,ho x,hv x,?_⟩
    intro f hf ht
    refine (hp x ⟨f,ht⟩ hf).trans ?_
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ V x
    · unfold pointPair
      rw [hs,he x y hy]
    exact (C.pointPair_vanish g (.inr (hf.zero_outside hy))).trans
      (C.pointPair_vanish g (.inr (hf.zero_outside hy))).symm

include hμ in
theorem defect_smooth (hg : C.SmoothHermitian g) (hb : C.IntegrallyBounded g L (μ := μ))
    (hm : 0 < m) (hell : C.IsElliptic Q) (he : C.ShiftKernel Q L) :
    ∃ s : C.compatible,∀ t : C.compactSections,L t = C.paired g μ s t.val :=
  C.localPair_global g hμ L (C.defect_local g hμ L Q hg hb hm hell he)

end ANNS.SmoothBundle.CoordinateCover
