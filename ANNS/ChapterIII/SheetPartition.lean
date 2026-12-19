module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Complex.Basic

/-! # ANNS III.2.99. A countable Borel partition into injective sheets up to critical points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Slicing

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Classical ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {s : Set E} {F : E → E} {v : E → ℂ}


omit [MeasurableSpace E] [BorelSpace E] in
theorem open_inj (hs : IsOpen s) (hf : ∀ z ∈ s,ContDiffAt ℝ 1 F z)
    {z : E} (hz : z ∈ s) (he : (fderiv ℝ F z).det ≠ 0) :
    ∃ U : Set E,IsOpen U ∧ U ⊆ s ∧ InjOn F U ∧ z ∈ U := by
  let := FiniteDimensional.completeSpace ℝ E
  let L := (LinearMap.equivOfDetNeZero (fderiv ℝ F z).toLinearMap he).toContinuousLinearEquiv
  have h : HasStrictFDerivAt F (L : E →L[ℝ] E) z :=
    (hf z hz).hasStrictFDerivAt ((hf z hz).differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  let e := h.toOpenPartialHomeomorph F
  exact ⟨s ∩ e.source,hs.inter e.open_source,inter_subset_left,
    e.injOn.mono inter_subset_right,hz,h.mem_toOpenPartialHomeomorph_source⟩

theorem sheets (hs : IsOpen s) (hf : ∀ z ∈ s,ContDiffAt ℝ 1 F z) :
    ∃ U : ℕ → Set E, (∀ i,MeasurableSet (U i) ∧ U i ⊆ s ∧ InjOn F (U i)) ∧
      Pairwise (Disjoint on U) ∧ ∀ z ∈ s,z ∉ ⋃ i,U i → (fderiv ℝ F z).det = 0 := by
  let I := {U : Set E // IsOpen U ∧ U ⊆ s ∧ InjOn F U}
  let e : I := ⟨∅,isOpen_empty,empty_subset _,injOn_empty _⟩
  let W : I → Set E := Subtype.val
  obtain ⟨t,ht,he⟩ := TopologicalSpace.isOpen_iUnion_countable W (fun i ↦ i.property.1)
  obtain ⟨u,hu⟩ := (ht.insert e).exists_eq_range (insert_nonempty _ _)
  let V := W ∘ u
  refine ⟨disjointed V,fun i ↦ ⟨MeasurableSet.disjointed
    (fun j ↦ show MeasurableSet (V j) from (u j).property.1.measurableSet) i,
    (disjointed_subset V i).trans (u i).property.2.1,
    (u i).property.2.2.mono (disjointed_subset V i)⟩,disjoint_disjointed _,?_⟩
  intro z hz h
  by_contra hn
  obtain ⟨D,hd,hsub,hi,hz'⟩ := open_inj hs hf hz hn
  have hm : z ∈ ⋃ i,W i := mem_iUnion.mpr ⟨⟨D,hd,hsub,hi⟩,hz'⟩
  rw [← he] at hm
  obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp hm
  obtain ⟨j,rfl⟩ := show i ∈ range u by rw [← hu]; exact mem_insert_of_mem _ hi
  apply h
  rw [iUnion_disjointed]
  exact mem_iUnion.mpr ⟨j,hzi⟩

end ANNS.ChapterIII.Slicing
