module

public import ANNS.ChapterI.BundleChartCompactValues

/-! # Actual compact test sections extended from a coordinate chart

A smooth model-valued function compactly supported in a chart target is
transported by the actual inverse trivialization and extended by zero.
Its smoothness, compact support and exact coordinate value are proved.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Set Function Filter Topology TopologicalSpace Bundle
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (C : CoordinateCover (E := E) (r := r) B) (j : C.Index)
    (φ : E → Fin r → ℂ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hU : tsupport φ ⊆ (C.chart j).target)

def localizedSection (x : M) : B x := by
  classical
  exact if x ∈ (C.chart j).source then (C.trivialization j).symmL ℂ x (φ (C.chart j x)) else 0

def localizedCarrier : Compacts M :=
  ⟨(C.chart j).symm '' tsupport φ,hs.image_of_continuousOn ((C.chart j).continuousOn_symm.mono hU)⟩

omit [T2Space M] [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B]
  [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem localizedCarrier_subset : (C.localizedCarrier j φ hs hU : Set M) ⊆ (C.chart j).source := by
  rintro _ ⟨y,hy,rfl⟩
  exact (C.chart j).map_target (hU hy)

omit [T2Space M] [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem localizedSection_zero {x : M} (hx : x ∉ C.localizedCarrier j φ hs hU) :
    C.localizedSection j φ x=0 := by
  unfold localizedSection
  split_ifs with hxU
  · have hz : φ (C.chart j x)=0 := by
      by_contra hn
      exact hx ⟨C.chart j x,subset_tsupport φ hn,(C.chart j).left_inv hxU⟩
    rw [hz,map_zero]
  · rfl

include hφ hs hU in
theorem localizedSection_contMDiff :
    ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,Fin r → ℂ)) ∞
      (fun x ↦ (⟨x,C.localizedSection j φ x⟩ : TotalSpace (Fin r → ℂ) B)) := by
  intro x
  by_cases hx : x ∈ (C.chart j).source
  · apply ((C.trivialization j).contMDiffAt_section_iff (C.source_subset j hx)).mpr
    have H := (hφ.contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas (C.chart_smooth j))).contMDiffAt
      ((C.chart j).open_source.mem_nhds hx)
    apply H.congr_of_eventuallyEq
    filter_upwards [(C.chart j).open_source.mem_nhds hx] with z hz
    change (C.trivialization j ⟨z,C.localizedSection j φ z⟩).2=φ (C.chart j z)
    rw [localizedSection,ite_eq_left hz,
      (C.trivialization j).symmL_apply (C.source_subset j hz)]
    exact congrArg Prod.snd ((C.trivialization j).apply_mk_symm (C.source_subset j hz) _)
  · have hxK : x ∉ C.localizedCarrier j φ hs hU := fun h ↦ hx (C.localizedCarrier_subset j φ hs hU h)
    apply (contMDiff_zeroSection ℝ B).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(C.localizedCarrier j φ hs hU).isCompact.isClosed.isOpen_compl.mem_nhds hxK] with z hz
    change (⟨z,C.localizedSection j φ z⟩ : TotalSpace (Fin r → ℂ) B)=⟨z,0⟩
    rw [C.localizedSection_zero j φ hs hU hz]

def localizedSmoothSection : ContMDiffSection 𝓘(ℝ,E) (Fin r → ℂ) ∞ B :=
  ⟨C.localizedSection j φ,C.localizedSection_contMDiff j φ hφ hs hU⟩

def localizedTest : C.compactSections :=
  ⟨C.sectionFamily (C.localizedSmoothSection j φ hφ hs hU),
    C.localizedCarrier j φ hs hU,(C.localizedCarrier j φ hs hU).isCompact,by
      intro x hx
      have he := congrArg (fun s : ContMDiffSection 𝓘(ℝ,E) (Fin r → ℂ) ∞ B ↦ s x)
        (C.glue_sectionFamily (C.localizedSmoothSection j φ hφ hs hU))
      exact he.trans (C.localizedSection_zero j φ hs hU hx)⟩

theorem localizedTest_coordinate {y : E} (hy : y ∈ (C.chart j).target) :
    C.coordinateValue (C.localizedTest j φ hφ hs hU).val j y=φ y := by
  ext i
  rw [show C.coordinateValue (C.localizedTest j φ hφ hs hU).val j y i=
    (C.coordinates (C.localizedSmoothSection j φ hφ hs hU) j i).val y from rfl,
    C.coordinates_apply _ j i hy]
  change (C.trivialization j).linearMapAt ℂ ((C.chart j).symm y)
    (C.localizedSection j φ ((C.chart j).symm y)) i=φ y i
  rw [localizedSection,ite_eq_left ((C.chart j).map_target hy),(C.chart j).right_inv hy]
  exact congrFun ((C.trivialization j).linearMapAt_symmₗ
    (C.source_subset j ((C.chart j).map_target hy)) (φ y)) i

theorem localizedTest_supported :
    (C.localizedTest j φ hφ hs hU).val ∈ C.supported (C.localizedCarrier j φ hs hU) := by
  intro x hx
  have he := congrArg (fun s : ContMDiffSection 𝓘(ℝ,E) (Fin r → ℂ) ∞ B ↦ s x)
    (C.glue_sectionFamily (C.localizedSmoothSection j φ hφ hs hU))
  exact he.trans (C.localizedSection_zero j φ hs hU hx)

end ANNS.SmoothBundle.CoordinateCover
