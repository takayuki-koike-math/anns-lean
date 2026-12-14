module

public import ANNS.ChapterI.MeasurableBundleGluing
public import ANNS.ChapterI.SmoothChartLocalLp
public import ANNS.ChapterI.LocallyLpOperations

/-! # Genuine mixed coordinate transitions for measurable bundle sections -/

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

def mixedTransition (j : C.Index) (k : D.Index) : OpenPartialHomeomorph E E :=
  (C.chart j).symm.trans (D.chart k)

omit [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem mixedTransition_inverse (j : C.Index) (k : D.Index) {y : E}
    (hy : y ∈ (C.mixedTransition D j k).source) :
    (D.chart k).symm (C.mixedTransition D j k y)=(C.chart j).symm y :=
  (D.chart k).left_inv hy.2

omit [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem mixedTransition_cover (j : C.Index) :
    (⋃ k,(C.mixedTransition D j k).source)=(C.chart j).target := by
  ext y
  constructor
  · rintro ⟨_,⟨k,rfl⟩,hy⟩
    exact hy.1
  · intro hy
    obtain ⟨k,hk⟩ := D.covers ((C.chart j).symm y)
    exact mem_iUnion.mpr ⟨k,hy,hk⟩

def mixedMatrix (j : C.Index) (k : D.Index) (y : E) : Matrix (Fin r) (Fin r) ℂ :=
  fun i a ↦ (D.trivialization k).coordChangeL ℂ (C.trivialization j)
    ((C.chart j).symm y) (Pi.single a 1) i

theorem mixedMatrix_continuous (j : C.Index) (k : D.Index) (i a : Fin r) :
    ContinuousOn (fun y ↦ C.mixedMatrix D j k y i a) (C.mixedTransition D j k).source := by
  have h : ContinuousOn (fun y ↦ ((D.trivialization k).coordChangeL ℂ
      (C.trivialization j) ((C.chart j).symm y) : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ)))
      (C.mixedTransition D j k).source :=
    (continuousOn_coordChange ℂ (D.trivialization k) (C.trivialization j)).comp
    ((C.chart j).continuousOn_symm.mono inter_subset_left)
    (fun y hy ↦ ⟨D.source_subset k hy.2,C.source_subset j ((C.chart j).map_target hy.1)⟩)
  exact (continuous_apply i).comp_continuousOn (h.clm_apply continuousOn_const)

theorem sectionCoordinate_mixed (s : ∀ x,B x) (j : C.Index) (k : D.Index) {y : E}
    (hy : y ∈ (C.mixedTransition D j k).source) (i : Fin r) :
    C.sectionCoordinate s j y i =
      ∑ a,C.mixedMatrix D j k y i a * D.sectionCoordinate s k (C.mixedTransition D j k y) a := by
  classical
  let x := (C.chart j).symm y
  have hxD : x ∈ (D.trivialization k).baseSet := D.source_subset k hy.2
  have hxC : x ∈ (C.trivialization j).baseSet := C.source_subset j ((C.chart j).map_target hy.1)
  let L := (D.trivialization k).coordChangeL ℂ (C.trivialization j) x
  let v := D.sectionCoordinate s k (C.mixedTransition D j k y)
  have hv : v=(D.trivialization k).linearMapAt ℂ x (s x) := by
    dsimp only [v,sectionCoordinate]
    rw [C.mixedTransition_inverse D j k hy]
  have hLv : L v=C.sectionCoordinate s j y := by
    rw [hv]
    dsimp only [L]
    rw [Trivialization.coordChangeL_apply (R := ℂ) _ _ ⟨hxD,hxC⟩]
    rw [← (D.trivialization k).symmₗ_apply (R := ℂ) hxD,
      (D.trivialization k).symmₗ_linearMapAt hxD]
    exact (congrFun ((C.trivialization j).coe_linearMapAt_of_mem hxC) (s x)).symm
  have hsum : v=∑ a : Fin r,v a • Pi.single a (1 : ℂ) := by
    ext a
    simp [Pi.single_apply]
  rw [← congrFun hLv i,hsum]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]

omit [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem mixedTransition_quasiMeasurePreserving (j : C.Index) (k : D.Index) :
    QuasiMeasurePreserving (C.mixedTransition D j k)
      (μ.restrict (C.mixedTransition D j k).source)
      (μ.restrict (C.mixedTransition D j k).target) := by
  apply CoordinateMeasureChange.quasiMeasurePreserving
  change DifferentiableOn ℝ ((C.chart j).symm.trans (D.chart k)).symm _
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]
  exact (SmoothChartLocalLp.transition_smooth (D.chart k) (C.chart j)
    (D.chart_smooth k) (C.chart_smooth j)).differentiableOn (by simp)

end ANNS.SmoothBundle.CoordinateCover
