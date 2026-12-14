module

public import ANNS.ChapterI.LocallyLp

/-! # Countable gluing modulo almost-everywhere equality, toward ANNS I.8.15

The pointwise choice of a covering set need not be measurable. Compatibility
outside a countable union of null sets proves that its output agrees a.e. with
each local representative, which proves measurability and uniqueness.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace ANNS.AEGluing

variable {X F ι : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [Countable ι]
    (μ : Measure X) (U : ι → Set X)

def representative (f : ι → X → F) (x : X) : F := by
  classical
  exact if h : ∃ i,x ∈ U i then f h.choose x else 0

theorem representative_eq_ae (hU : ∀ i, MeasurableSet (U i)) (f : ι → X → F)
    (hcompat : ∀ i j, f i =ᵐ[μ.restrict (U i ∩ U j)] f j) (i : ι) :
    representative U f =ᵐ[μ.restrict (U i)] f i := by
  have hj (j : ι) : ∀ᵐ x ∂μ.restrict (U i),x ∈ U j → f i x=f j x := by
    apply (ae_restrict_iff' (hU j)).mp
    simpa only [Filter.EventuallyEq,Measure.restrict_restrict (hU j),inter_comm] using hcompat i j
  filter_upwards [ae_all_iff.mpr hj,ae_restrict_mem (hU i)] with x hx hxi
  have hc : ∃ j,x ∈ U j := ⟨i,hxi⟩
  simp only [representative,dite_eq_left hc]
  exact (hx hc.choose hc.choose_spec).symm

theorem representative_aestronglyMeasurable (hU : ∀ i, MeasurableSet (U i)) (f : ι → X → F)
    (hf : ∀ i,AEStronglyMeasurable (f i) (μ.restrict (U i)))
    (hcompat : ∀ i j,f i =ᵐ[μ.restrict (U i ∩ U j)] f j) :
    AEStronglyMeasurable (representative U f) (μ.restrict (⋃ i,U i)) := by
  apply aestronglyMeasurable_iUnion_iff.mpr
  intro i
  exact (hf i).congr (representative_eq_ae μ U hU f hcompat i).symm

omit [NormedAddCommGroup F] in
theorem ae_eq_of_cover {f g : X → F}
    (h : ∀ i,f =ᵐ[μ.restrict (U i)] g) : f =ᵐ[μ.restrict (⋃ i,U i)] g :=
  (ae_restrict_iUnion_iff U (fun x ↦ f x=g x)).mpr h

/-- Compatible a.e. data glue, and the resulting representative is unique modulo a.e. equality. -/
theorem exists_glue (hU : ∀ i,MeasurableSet (U i)) (f : ι → X → F)
    (hf : ∀ i,AEStronglyMeasurable (f i) (μ.restrict (U i)))
    (hcompat : ∀ i j,f i =ᵐ[μ.restrict (U i ∩ U j)] f j) :
    ∃ g : X → F,AEStronglyMeasurable g (μ.restrict (⋃ i,U i)) ∧
      (∀ i,g =ᵐ[μ.restrict (U i)] f i) ∧
      ∀ h : X → F,(∀ i,h =ᵐ[μ.restrict (U i)] f i) → h =ᵐ[μ.restrict (⋃ i,U i)] g := by
  refine ⟨representative U f,representative_aestronglyMeasurable μ U hU f hf hcompat,
    representative_eq_ae μ U hU f hcompat,?_⟩
  intro h hh
  exact ae_eq_of_cover μ U (fun i ↦ (hh i).trans (representative_eq_ae μ U hU f hcompat i).symm)

variable [TopologicalSpace X] [OpensMeasurableSpace X]

/-- Local Lp data glue in the actual a.e. sense, for every exponent including infinity. -/
theorem representative_localLp (hU : ∀ i,IsOpen (U i)) (f : ι → X → F) (p : ℝ≥0∞)
    (hf : ∀ i,LocalLp.On (f i) p μ (U i))
    (hcompat : ∀ i j,f i =ᵐ[μ.restrict (U i ∩ U j)] f j) :
    LocalLp.On (representative U f) p μ (⋃ i,U i) := by
  apply (LocalLp.on_iff_open_cover U hU (fun i ↦ subset_iUnion U i) ?_).mpr
  · intro i
    exact (hf i).congr (representative_eq_ae μ U (fun j ↦ (hU j).measurableSet) f hcompat i).symm
  · intro x hx
    exact mem_iUnion.mp hx

end ANNS.AEGluing
