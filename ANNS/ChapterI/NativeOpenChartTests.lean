module

public import ANNS.ChapterI.BundleOpenConnection
public import ANNS.ChapterI.BundleFrechetEvaluation
public import ANNS.ChapterI.FrechetEvaluationCriteria
public import ANNS.ChapterI.OpenEuclideanForms
public import ANNS.ChapterI.SmoothFormPullback
public import ANNS.ChapterI.NativeOpenPrimalForms
public import ANNS.ChapterI.CompactDeRhamQuotient

/-! # Native compact tests in an adapted chart

Compact support inside the chart allows genuine extension by zero, including
smoothness across the chart boundary. No global trivialization is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.BundleConnection.OpenChart
open ConnectionForms
open scoped Distributions

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (U : Opens M) (j : A.Index) (hU : (U : Set M) ⊆ (A.chart j).source) {p : ℕ}

local instance chartModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance chartModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance chartModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance chartFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

abbrev domain := Primal.Open.domain A U j

def imageCompact (S : Compacts M) (hS : (S : Set M) ⊆ U) : Compacts E :=
  ⟨A.chart j '' (S : Set M),S.isCompact.image_of_continuousOn
    ((A.chart j).continuousOn.mono (hS.trans hU))⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [∀ x,NormedSpace ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem imageCompact_subset (S : Compacts M) (hS : (S : Set M) ⊆ U) :
    (imageCompact A U j hU S hS : Set E) ⊆ domain A U j := by
  rintro y ⟨x,hx,rfl⟩
  refine ⟨(A.chart j).map_source (hU (hS hx)),?_⟩
  change (A.chart j).symm (A.chart j x) ∈ U
  rw [(A.chart j).left_inv (hU (hS hx))]
  exact hS hx

def toOpen (f : Forms A p) : OpenEuclideanForms.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p :=
  OpenEuclideanForms.pack (domain A U j) (coordinate A ((A.formCover (Fin p)).glue f) j)
    ((coordinate_smooth A f j).mono inter_subset_left)

theorem toOpen_apply (f : Forms A p) {y : E} (hy : y ∈ domain A U j) :
    toOpen A U j f y=coordinate A ((A.formCover (Fin p)).glue f) j y :=
  OpenEuclideanForms.pack_apply_mem (domain A U j) _ _ hy

theorem toOpen_zero_outside (f : Forms A p) (S : Compacts M) (hf : f ∈ (A.formCover (Fin p)).supported S)
    {y : E} (hy : y ∉ A.chart j '' (S : Set M)) : toOpen A U j f y=0 := by
  by_cases hyt : y ∈ domain A U j
  · have hn : (A.chart j).symm y ∉ S := fun h ↦ hy ⟨(A.chart j).symm y,h,(A.chart j).right_inv hyt.1⟩
    rw [toOpen_apply A U j f hyt]
    have hz : (A.formCover (Fin p)).glue f ((A.coefficientCover.chart j).symm y)=0 := hf _ hn
    unfold coordinate SmoothBundle.CoordinateCover.dualFormCoordinate
    rw [hz]
    rfl
  · exact OpenEuclideanForms.apply_notMem (domain A U j) _ hyt

include hU in
theorem toOpen_smooth (f : Forms A p) (S : Compacts M) (hS : (S : Set M) ⊆ U)
    (hf : f ∈ (A.formCover (Fin p)).supported S) : ContDiff ℝ ∞ (toOpen A U j f : E → _) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ domain A U j
  · exact ((toOpen A U j f).property.1.contDiffAt ((domain A U j).isOpen.mem_nhds hy))
  · have hn : y ∉ imageCompact A U j hU S hS := fun h ↦ hy (imageCompact_subset A U j hU S hS h)
    have he : (toOpen A U j f : E → _)=ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [(imageCompact A U j hU S hS).isCompact.isClosed.isOpen_compl.mem_nhds hn] with z hz
      exact toOpen_zero_outside A U j f S hf hz
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem toOpen_tsupport (f : Forms A p) (S : Compacts M) (hS : (S : Set M) ⊆ U)
    (hf : f ∈ (A.formCover (Fin p)).supported S) :
    tsupport (toOpen A U j f : E → _) ⊆ imageCompact A U j hU S hS :=
  closure_minimal (fun _ hy ↦ by
    by_contra hn
    exact hy (toOpen_zero_outside A U j f S hf hn)) (imageCompact A U j hU S hS).isCompact.isClosed

def toTest (f : OpenTests A U p) : CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p :=
  ⟨toOpen A U j f.val,by
    obtain ⟨S,hS,hf⟩ := f.property
    exact toOpen_smooth A U j hU f.val S hS hf,
  by
    obtain ⟨S,hS,hf⟩ := f.property
    exact (imageCompact A U j hU S hS).isCompact.of_isClosed_subset (isClosed_tsupport _)
      (toOpen_tsupport A U j hU f.val S hS hf),
  by
    obtain ⟨S,hS,hf⟩ := f.property
    exact (toOpen_tsupport A U j hU f.val S hS hf).trans (imageCompact_subset A U j hU S hS)⟩

def toTestLM : OpenTests A U p →ₗ[ℂ]
    CompactDeRham.Space (F := (Fin r → ℂ) →L[ℂ] ℂ) (domain A U j) p where
  toFun := toTest A U j hU
  map_add' f g := by
    apply TestFunction.ext
    intro y
    by_cases hy : y ∈ domain A U j
    · change toOpen A U j (f+g).val y=toOpen A U j f.val y+toOpen A U j g.val y
      rw [toOpen_apply A U j _ hy,toOpen_apply A U j f.val hy,toOpen_apply A U j g.val hy]
      rw [← coordinateCLM_apply A j hy.1,← coordinateCLM_apply A j hy.1,← coordinateCLM_apply A j hy.1]
      exact (coordinateCLM A j y).map_add f.val g.val
    · change toOpen A U j (f+g).val y=toOpen A U j f.val y+toOpen A U j g.val y
      simp only [OpenEuclideanForms.apply_notMem (domain A U j) _ hy,add_zero]
  map_smul' z f := by
    apply TestFunction.ext
    intro y
    by_cases hy : y ∈ domain A U j
    · change toOpen A U j (z • f).val y=z • toOpen A U j f.val y
      rw [toOpen_apply A U j _ hy,toOpen_apply A U j f.val hy]
      rw [← coordinateCLM_apply A j hy.1,← coordinateCLM_apply A j hy.1]
      exact (coordinateCLM A j y).map_smul z f.val
    · change toOpen A U j (z • f).val y=z • toOpen A U j f.val y
      simp only [OpenEuclideanForms.apply_notMem (domain A U j) _ hy,smul_zero]

end ANNS.BundleConnection.OpenChart
