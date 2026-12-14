module

public import ANNS.ChapterI.LocallyLpBundleClasses

/-! # Local Lp of a section supported in one coordinate chart

A closed support inside a chart allows the local condition in that chart
to be transported to every chart. The complementary open region is zero.
No global local-Lp or coordinate-invariance assumption is used.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal Classical

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem locallyLpSection_of_supported_chart (p : ℝ≥0∞) (s : ∀ x,B x)
    (i : C.Index) {K : Set M} (hK : IsClosed K) (hKi : K ⊆ (C.chart i).source)
    (hs : ∀ x,x ∉ K → s x=0)
    (hf : ∀ a,LocalLp.On (fun y ↦ C.sectionCoordinate s i y a) p μ (C.chart i).target) :
    C.LocallyLpSection μ p s := by
  intro j a
  let e := C.mixedTransition C j i
  let Z := C.chart j '' ((C.chart j).source ∩ Kᶜ)
  have hZ : IsOpen Z := (C.chart j).isOpen_image_source_inter hK.isOpen_compl
  have hZT : Z ⊆ (C.chart j).target := by
    rintro _ ⟨x,hx,rfl⟩
    exact (C.chart j).map_source hx.1
  have hsource : LocalLp.On (fun y ↦ C.sectionCoordinate s j y a) p μ e.source := by
    have hf' (b : Fin r) : LocalLp.On
        ((fun y ↦ C.sectionCoordinate s i y b) ∘ e) p μ e.source := by
      apply (SmoothChartLocalLp.localLp_transition_iff (C.chart j) (C.chart i)
        (C.chart_smooth j) (C.chart_smooth i) μ _ p).mpr
      exact (hf b).mono inter_subset_left
    have hmatrix := LocalLp.on_matrix (C.mixedMatrix C j i)
      (fun b ↦ (fun y ↦ C.sectionCoordinate s i y b) ∘ e) e.open_source
      (C.mixedMatrix_continuous C j i) hf' a
    apply hmatrix.congr
    filter_upwards [ae_restrict_mem e.open_source.measurableSet] with y hy
    exact (C.sectionCoordinate_mixed C s j i hy a).symm
  have hzero : LocalLp.On (fun y ↦ C.sectionCoordinate s j y a) p μ Z := by
    apply (LocalLp.on_zero (X := E) (F := ℂ) (p := p) (μ := μ) (U := Z)).congr
    filter_upwards [ae_restrict_mem hZ.measurableSet] with y hy
    obtain ⟨x,hx,rfl⟩ := hy
    have hn : (C.chart j).symm (C.chart j x) ∉ K := by
      rw [(C.chart j).left_inv hx.1]
      exact hx.2
    simp only [sectionCoordinate,hs _ hn,map_zero,Pi.zero_apply]
  let U : Bool → Set E := fun b ↦ if b then e.source else Z
  apply (LocalLp.on_iff_open_cover U (by intro b; cases b; exact hZ; exact e.open_source)
    (by intro b; cases b; exact hZT; exact inter_subset_left) ?_).mpr
  · intro b
    cases b
    · exact hzero
    · exact hsource
  · intro y hy
    by_cases hx : (C.chart j).symm y ∈ K
    · exact ⟨true,hy,hKi hx⟩
    · exact ⟨false,(C.chart j).symm y,⟨(C.chart j).map_target hy,hx⟩,(C.chart j).right_inv hy⟩

end ANNS.SmoothBundle.CoordinateCover
