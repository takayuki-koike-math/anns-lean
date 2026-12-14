module

public import ANNS.ChapterI.MeasurableBundleCoordinates

/-! # Independence of measurable and locally Lp section predicates from the cover -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C D : CoordinateCover (E := E) (r := r) B)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

def MeasurableSection (s : ∀ x,B x) : Prop :=
  ∀ j i,AEStronglyMeasurable (fun y ↦ C.sectionCoordinate s j y i) (μ.restrict (C.chart j).target)

def LocallyLpSection (p : ℝ≥0∞) (s : ∀ x,B x) : Prop :=
  ∀ j i,LocalLp.On (fun y ↦ C.sectionCoordinate s j y i) p μ (C.chart j).target

def AESectionEq (s t : ∀ x,B x) : Prop :=
  ∀ j,∀ᵐ y ∂μ.restrict (C.chart j).target,s ((C.chart j).symm y)=t ((C.chart j).symm y)

variable [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ]

theorem measurableSection_of_cover (s : ∀ x,B x) (hs : D.MeasurableSection μ s) :
    C.MeasurableSection μ s := by
  intro j i
  rw [← C.mixedTransition_cover D j]
  apply aestronglyMeasurable_iUnion_iff.mpr
  intro k
  let e := C.mixedTransition D j k
  have hf (a : Fin r) : AEStronglyMeasurable
      (fun y ↦ D.sectionCoordinate s k (e y) a) (μ.restrict e.source) :=
    ((hs k a).mono_set (show e.target ⊆ (D.chart k).target from inter_subset_left)).comp_quasiMeasurePreserving
      (C.mixedTransition_quasiMeasurePreserving D μ j k)
  have hA (a : Fin r) : AEStronglyMeasurable (fun y ↦ C.mixedMatrix D j k y i a)
      (μ.restrict e.source) :=
    ((C.mixedMatrix_continuous D j k i a).aemeasurable e.open_source.measurableSet).aestronglyMeasurable
  have hsum : AEStronglyMeasurable
      (fun y ↦ ∑ a,C.mixedMatrix D j k y i a * D.sectionCoordinate s k (e y) a)
      (μ.restrict e.source) := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro a _
    exact (hA a).mul (hf a)
  apply hsum.congr
  filter_upwards [ae_restrict_mem e.open_source.measurableSet] with y hy
  exact (C.sectionCoordinate_mixed D s j k hy i).symm

theorem measurableSection_iff (s : ∀ x,B x) :
    C.MeasurableSection μ s ↔ D.MeasurableSection μ s :=
  ⟨D.measurableSection_of_cover C μ s,C.measurableSection_of_cover D μ s⟩

theorem locallyLpSection_of_cover (p : ℝ≥0∞) (s : ∀ x,B x) (hs : D.LocallyLpSection μ p s) :
    C.LocallyLpSection μ p s := by
  intro j i
  apply (LocalLp.on_iff_open_cover (fun k ↦ (C.mixedTransition D j k).source)
    (fun k ↦ (C.mixedTransition D j k).open_source) (fun _ ↦ inter_subset_left)
    (fun y hy ↦ by
      change y ∈ (C.chart j).target at hy
      rw [← C.mixedTransition_cover D j] at hy
      exact mem_iUnion.mp hy)).mpr
  intro k
  let e := C.mixedTransition D j k
  have hf (a : Fin r) : LocalLp.On (fun y ↦ D.sectionCoordinate s k (e y) a) p μ e.source :=
    (SmoothChartLocalLp.localLp_transition_iff (C.chart j) (D.chart k)
      (C.chart_smooth j) (D.chart_smooth k) μ (fun y ↦ D.sectionCoordinate s k y a) p).mpr
        ((hs k a).mono inter_subset_left)
  apply (LocalLp.on_matrix (C.mixedMatrix D j k)
    (fun a y ↦ D.sectionCoordinate s k (e y) a) e.open_source
    (C.mixedMatrix_continuous D j k) hf i).congr
  filter_upwards [ae_restrict_mem e.open_source.measurableSet] with y hy
  exact (C.sectionCoordinate_mixed D s j k hy i).symm

theorem locallyLpSection_iff (p : ℝ≥0∞) (s : ∀ x,B x) :
    C.LocallyLpSection μ p s ↔ D.LocallyLpSection μ p s :=
  ⟨D.locallyLpSection_of_cover C μ p s,C.locallyLpSection_of_cover D μ p s⟩

omit [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem aeSectionEq_of_cover (s t : ∀ x,B x) (h : D.AESectionEq μ s t) :
    C.AESectionEq μ s t := by
  intro j
  rw [← C.mixedTransition_cover D j]
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro k
  let e := C.mixedTransition D j k
  have hd := ae_restrict_of_ae_restrict_of_subset
    (show e.target ⊆ (D.chart k).target from inter_subset_left) (h k)
  filter_upwards [(C.mixedTransition_quasiMeasurePreserving D μ j k).ae hd,
    ae_restrict_mem e.open_source.measurableSet] with y hy hys
  exact (congrArg (fun x : M ↦ s x=t x) (C.mixedTransition_inverse D j k hys)).mp hy

omit [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem aeSectionEq_iff (s t : ∀ x,B x) : C.AESectionEq μ s t ↔ D.AESectionEq μ s t :=
  ⟨D.aeSectionEq_of_cover C μ s t,C.aeSectionEq_of_cover D μ s t⟩

end ANNS.SmoothBundle.CoordinateCover
