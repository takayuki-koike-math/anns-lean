module

public import ANNS.ChapterI.MeasurableBundleCoordinates
public import ANNS.ChapterI.SmoothBundleSections
public import ANNS.ChapterI.PartialJetBounds

/-! # Higher-derivative estimates for the actual bundle transition matrices -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle IsManifold
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open SmoothFunctions SmoothPartials

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (C : CoordinateCover (E := E) (r := r) B)

theorem mixedMatrix_smooth (D : CoordinateCover (E := E) (r := r) B)
    (j : C.Index) (k : D.Index) (i a : Fin r) :
    ContDiffOn ℝ ∞ (fun y ↦ C.mixedMatrix D j k y i a) (C.mixedTransition D j k).source := by
  have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,(Fin r → ℂ) →L[ℝ] (Fin r → ℂ)) ∞
      (fun y ↦ ((D.trivialization k).coordChangeL ℝ (C.trivialization j)
        ((C.chart j).symm y) : (Fin r → ℂ) →L[ℝ] (Fin r → ℂ)))
      (C.mixedTransition D j k).source :=
    (contMDiffOn_coordChangeL (IB := 𝓘(ℝ,E)) (D.trivialization k) (C.trivialization j)).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas (C.chart_smooth j)).mono inter_subset_left)
      (fun y hy ↦ ⟨D.source_subset k hy.2,C.source_subset j ((C.chart j).map_target hy.1)⟩)
  have h := (contDiffOn_pi.mp (hc.contDiffOn.clm_apply (contDiffOn_const (c := Pi.single a (1 : ℂ))))) i
  apply h.congr
  intro y hy
  have hd : (C.chart j).symm y ∈ (D.trivialization k).baseSet := D.source_subset k hy.2
  have hj := C.source_subset j ((C.chart j).map_target hy.1)
  change (D.trivialization k).coordChangeL ℂ (C.trivialization j) ((C.chart j).symm y) (Pi.single a 1) i =
    (D.trivialization k).coordChangeL ℝ (C.trivialization j) ((C.chart j).symm y) (Pi.single a 1) i
  rw [Trivialization.coordChangeL_apply (R := ℂ) _ _ ⟨hd,hj⟩,
    Trivialization.coordChangeL_apply (R := ℝ) _ _ ⟨hd,hj⟩]

omit [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem coordinateFamily_mixed (f : C.compatible) (j k : C.Index) {y : E}
    (hy : y ∈ (C.mixedTransition C j k).source) (i : Fin r) :
    (f.val j i).val y=∑ a,C.mixedMatrix C j k y i a * (f.val k a).val (C.mixedTransition C j k y) := by
  have h := C.sectionCoordinate_mixed C (C.glue f) j k hy i
  have hj := C.coordinate_glue f j hy.1
  have hk := C.coordinate_glue f k ((C.mixedTransition C j k).mapsTo hy).1
  change C.sectionCoordinate (C.glue f) j y=(fun i ↦ (f.val j i).val y) at hj
  change C.sectionCoordinate (C.glue f) k (C.mixedTransition C j k y)=
    (fun i ↦ (f.val k i).val (C.mixedTransition C j k y)) at hk
  simpa only [hj,hk] using h

variable {d : ℕ} (b : Module.Basis (Fin d) ℝ E)

theorem coordinate_partial_transition_bound (j k : C.Index) (i : Fin r)
    {S : Set E} (hS : IsCompact S) (hSV : S ⊆ (C.mixedTransition C j k).source) (n : ℕ) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ (f : C.compatible),∀ x ∈ S,∀ B : ℝ,0 ≤ B →
      (∀ a,∀ q ≤ n,∀ α : MultiIndex d q,
        ‖coordinatePartial b α (f.val k a).val (C.mixedTransition C j k x)‖ ≤ B) →
      ∀ α : MultiIndex d n,‖coordinatePartial b α (f.val j i).val x‖ ≤ c * B := by
  let e := C.mixedTransition C j k
  obtain ⟨c,hc,hb⟩ := PartialJetBounds.matrix_partial_bound b (C.chart k).open_target e.open_source
    hS hSV e (SmoothChartLocalLp.transition_smooth (C.chart j) (C.chart k)
      (C.chart_smooth j) (C.chart_smooth k)) (fun y hy ↦ (C.chart k).map_source hy.2)
    (fun a y ↦ C.mixedMatrix C j k y i a) (fun a ↦ C.mixedMatrix_smooth C j k i a) n
  refine ⟨c,hc,?_⟩
  intro f x hx B hB hpartial α
  have heq : (f.val j i).val =ᶠ[𝓝 x] (fun y ↦ ∑ a,C.mixedMatrix C j k y i a * (f.val k a).val (e y)) :=
    Filter.eventually_of_mem (e.open_source.mem_nhds (hSV hx))
      (fun y hy ↦ C.coordinateFamily_mixed f j k hy i)
  have hderiv := (heq.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds
  have hsmooth : ContDiffOn ℝ ∞ (fun y ↦ ∑ a,C.mixedMatrix C j k y i a * (f.val k a).val (e y)) e.source :=
    ContDiffOn.sum (fun a _ ↦ (C.mixedMatrix_smooth C j k i a).mul
      ((f.val k a).property.1.comp (SmoothChartLocalLp.transition_smooth (C.chart j) (C.chart k)
        (C.chart_smooth j) (C.chart_smooth k)) (fun y hy ↦ (C.chart k).map_source hy.2)))
  have hpartialEq := congrArg (fun A : E [×n]→L[ℝ] ℂ ↦ A (b ∘ canonicalDirections α)) hderiv
  rw [← partial_eq_iteratedFDeriv b (C.chart j).open_target (f.val j i).property.1 α (hSV hx).1,
    ← partial_eq_iteratedFDeriv b e.open_source hsmooth α (hSV hx)] at hpartialEq
  rw [hpartialEq]
  exact hb (fun a ↦ (f.val k a).val) (fun a ↦ (f.val k a).property.1) x hx B hB hpartial α

end ANNS.SmoothBundle.CoordinateCover
