module

public import ANNS.ChapterI.BundleOpenTests
public import ANNS.ChapterI.BundleChartCompactValues

/-! # Relative smooth multiplication on actual bundle tests

A weight need only be smooth on the open containing the test support.
Its local vanishing at the other boundary proves compact support in the
smaller open. The section is the actual pointwise product in each fiber.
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

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B) [T2Space M]
    (W : Opens M) (a : M → ℂ) (ha : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ a W)

include ha in
theorem openWeightedCoordinate_smooth (f : C.OpenTestSpace W) (j : C.Index) (i : Fin r) :
    ContDiffOn ℝ ∞ (fun y ↦ a ((C.chart j).symm y)*(f.val.val j i).val y) (C.chart j).target := by
  obtain ⟨K,hKW,hf⟩ := f.property
  intro y hy
  by_cases hW : (C.chart j).symm y ∈ W
  · let D : Opens E := ⟨(C.chart j).target ∩ (C.chart j).symm ⁻¹' W,
        (C.chart j).isOpen_inter_preimage_symm W.isOpen⟩
    have hs : ContDiffOn ℝ ∞ (fun z ↦ a ((C.chart j).symm z)) D :=
      contMDiffOn_iff_contDiffOn.mp (ha.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (C.chart_smooth j)).mono (fun _ hz ↦ hz.1))
        (fun _ hz ↦ hz.2))
    exact ((hs.contDiffAt (D.isOpen.mem_nhds ⟨hy,hW⟩)).mul
      (((f.val.val j i).property.1).contDiffAt ((C.chart j).open_target.mem_nhds hy))).contDiffWithinAt
  · have hK : (C.chart j).symm y ∉ K := fun h ↦ hW (hKW h)
    have hz : (fun z ↦ a ((C.chart j).symm z)*(f.val.val j i).val z)=ᶠ[𝓝 y] (fun _ ↦ 0) := by
      filter_upwards [(C.chart j).open_target.mem_nhds hy,
        ((C.chart j).continuousAt_symm hy).eventually (K.isCompact.isClosed.isOpen_compl.mem_nhds hK)] with z hz hzK
      have H := congrFun (C.coordinateValue_zero_of_supported f.val hf j hz hzK) i
      change (f.val.val j i).val z=0 at H
      rw [H,mul_zero]
    exact (contDiffAt_const.congr_of_eventuallyEq hz).contDiffWithinAt

def openWeightedFamily (f : C.OpenTestSpace W) : C.Family := fun j i ↦
  ⟨fun y ↦ a ((C.chart j).symm y)*(f.val.val j i).val y,C.openWeightedCoordinate_smooth W a ha f j i,
    fun y hy ↦ (congrArg (a ((C.chart j).symm y)*·) ((f.val.val j i).property.2 y hy)).trans (mul_zero _)⟩

theorem openWeightedFamily_localValue (f : C.OpenTestSpace W) (j : C.Index)
    {x : M} (hx : x ∈ (C.chart j).source) :
    C.localValue (C.openWeightedFamily W a ha f) j x=a x • C.localValue f.val.val j x := by
  unfold localValue
  rw [← map_smul]
  congr 1
  funext i
  change a ((C.chart j).symm (C.chart j x))*(f.val.val j i).val (C.chart j x)=
    a x*(f.val.val j i).val (C.chart j x)
  rw [(C.chart j).left_inv hx]

def openWeightedSmooth (f : C.OpenTestSpace W) : C.compatible :=
  ⟨C.openWeightedFamily W a ha f,by
    intro j k x
    rw [C.openWeightedFamily_localValue W a ha f j x.property.1,
      C.openWeightedFamily_localValue W a ha f k x.property.2,f.val.property j k x]⟩

theorem openWeightedSmooth_glue (f : C.OpenTestSpace W) (x : M) :
    C.glue (C.openWeightedSmooth W a ha f) x=a x • C.glue f.val x := by
  obtain ⟨j,hj⟩ := C.covers x
  rw [C.glue_eq _ j hj,C.glue_eq f.val j hj]
  exact C.openWeightedFamily_localValue W a ha f j hj

theorem openWeightedSmooth_supported (f : C.OpenTestSpace W) (K : Compacts M)
    (hf : f.val ∈ C.supported K) :
    C.openWeightedSmooth W a ha f ∈ C.supported ((K : Set M) ∩ tsupport a) := by
  intro x hx
  change C.glue (C.openWeightedSmooth W a ha f) x=0
  rw [C.openWeightedSmooth_glue]
  by_cases hK : x ∈ K
  · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx ⟨hK,h⟩),zero_smul]
  · rw [show C.glue f.val x=0 from hf x hK,smul_zero]

variable (U : Opens M) (hzero : ∀ x ∈ W,x ∉ U → a=ᶠ[𝓝 x] 0)

def weightedSupport (K : OpenSupport W) : OpenSupport U :=
  ⟨⟨(K.val : Set M) ∩ tsupport a,K.val.isCompact.inter_right (isClosed_tsupport a)⟩,by
    intro x hx
    by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hzero x (K.property hx.1) hn)) hx.2⟩

def openWeighted (f : C.OpenTestSpace W) : C.OpenTestSpace U :=
  ⟨C.openWeightedSmooth W a ha f,by
    obtain ⟨K,hKW,hf⟩ := f.property
    exact ⟨(weightedSupport W a U hzero ⟨K,hKW⟩).val,
      (weightedSupport W a U hzero ⟨K,hKW⟩).property,C.openWeightedSmooth_supported W a ha f K hf⟩⟩

theorem openWeighted_glue (f : C.OpenTestSpace W) (x : M) :
    C.glue (C.openWeighted W a ha U hzero f).val x=a x • C.glue f.val x :=
  C.openWeightedSmooth_glue W a ha f x

def openWeightedLM : C.OpenTestSpace W →ₗ[ℂ] C.OpenTestSpace U where
  toFun := C.openWeighted W a ha U hzero
  map_add' f g := by
    apply Subtype.ext
    apply C.glue_injective
    funext x
    rw [C.openWeighted_glue]
    change a x • C.globalEvaluation x (f.val+g.val)=C.globalEvaluation x
      ((C.openWeighted W a ha U hzero f).val+(C.openWeighted W a ha U hzero g).val)
    rw [map_add,map_add]
    change a x • (C.glue f.val x+C.glue g.val x)=
      C.glue (C.openWeighted W a ha U hzero f).val x+C.glue (C.openWeighted W a ha U hzero g).val x
    rw [C.openWeighted_glue,C.openWeighted_glue,smul_add]
  map_smul' z f := by
    apply Subtype.ext
    apply C.glue_injective
    funext x
    rw [C.openWeighted_glue]
    change a x • C.globalEvaluation x (z • f.val)=C.globalEvaluation x
      (z • (C.openWeighted W a ha U hzero f).val)
    rw [map_smul,map_smul]
    change a x • (z • C.glue f.val x)=z • C.glue (C.openWeighted W a ha U hzero f).val x
    rw [C.openWeighted_glue,smul_comm]

end ANNS.SmoothBundle.CoordinateCover
