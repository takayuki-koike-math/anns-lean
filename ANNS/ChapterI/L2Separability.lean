module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Function.L2Space

/-! # ANNS I.6.21–22: separability of L²

The hypothesis is countable generation **modulo null sets**, as in ANNS. We add a
countable finite-measure covering to the generators, trim the measure to that
countably generated sigma algebra, and transport its measure-dense family back
using almost-everywhere equality. Mathlib's simple-function argument then supplies
the countable dense subset of complex L², as in Appendix pp. 826–827.
-/

@[expose] public section

open Set MeasureTheory MeasurableSpace
open TopologicalSpace (SeparableSpace)
open scoped ENNReal symmDiff

namespace ANNS.Measure

variable {X : Type*} [m : MeasurableSpace X]

/-- The exact measurable-set hypothesis of I.6.21; the ambient sigma algebra need
not itself be countably generated. -/
def CountablyGeneratedModuloNull (μ : MeasureTheory.Measure X) : Prop :=
  ∃ G : Set (Set X), G.Countable ∧ (∀ s ∈ G, MeasurableSet s) ∧
    ∀ s, MeasurableSet s → ∃ t, @MeasurableSet X (generateFrom G) t ∧ s =ᵐ[μ] t

/-- An actually countably generated sigma algebra satisfies the modulo-null condition. -/
theorem moduloNull_of_countablyGenerated (μ : MeasureTheory.Measure X) [CountablyGenerated X] :
    CountablyGeneratedModuloNull μ := by
  refine ⟨countableGeneratingSet X, countable_countableGeneratingSet,
    fun _ hs ↦ measurableSet_countableGeneratingSet hs, fun s hs ↦ ⟨s, ?_, ?_⟩⟩
  · rwa [generateFrom_countableGeneratingSet]
  · exact Filter.Eventually.of_forall fun _ ↦ Iff.rfl

/-- Countable generation modulo null sets gives a countable measure-dense family.
The finite-measure covering is included before trimming, preserving sigma-finiteness. -/
theorem isSeparable_of_modulo_null (μ : MeasureTheory.Measure X) [SigmaFinite μ]
    (h : CountablyGeneratedModuloNull μ) : MeasureTheory.IsSeparable μ := by
  obtain ⟨G, hG, hmG, hmod⟩ := h
  let F := μ.toFiniteSpanningSetsIn
  let G' := G ∪ Set.range F.set
  let m₀ := generateFrom G'
  have hle : m₀ ≤ m := generateFrom_le (by
    intro s hs
    rcases hs with hs | ⟨n, rfl⟩
    · exact hmG s hs
    · exact F.set_mem n)
  have hf (n : ℕ) : @MeasurableSet X m₀ (F.set n) :=
    measurableSet_generateFrom (Or.inr ⟨n, rfl⟩)
  let ν := μ.trim hle
  let : @CountablyGenerated X m₀ := ⟨G', hG.union (countable_range F.set), rfl⟩
  let cover : ν.FiniteSpanningSetsIn Set.univ :=
    { set := F.set
      set_mem := fun _ ↦ Set.mem_univ _
      finite := fun n ↦ by
        rw [MeasureTheory.trim_measurableSet_eq hle (hf n)]
        exact F.finite n
      spanning := F.spanning }
  let : SigmaFinite ν := cover.sigmaFinite
  let : MeasureTheory.IsSeparable ν := isSeparable_of_sigmaFinite ν
  obtain ⟨A, hAcount, hA⟩ := exists_countable_measureDense ν
  refine @MeasureTheory.IsSeparable.mk X m μ ⟨A, hAcount, ?_⟩
  refine @MeasureTheory.Measure.MeasureDense.mk X m μ A
    (fun s hs ↦ hle s (hA.measurable s hs)) ?_
  intro s hs hfin ε hε
  obtain ⟨t, ht, hst⟩ := hmod s hs
  have ht₀ : @MeasurableSet X m₀ t := generateFrom_mono (show G ⊆ G' from subset_union_left) t ht
  have hνt : ν t = μ s := (trim_measurableSet_eq hle ht₀).trans (measure_congr hst.symm)
  obtain ⟨a, ha, hea⟩ := hA.approx t ht₀ (hνt ▸ hfin) ε hε
  refine ⟨a, ha, ?_⟩
  have hν : ν (t ∆ a) = μ (t ∆ a) := trim_measurableSet_eq hle
    (@MeasurableSet.symmDiff X m₀ t a ht₀ (hA.measurable a ha))
  rw [hν] at hea
  simpa only [measure_congr (ae_eq_set_symmDiff hst (Filter.Eventually.of_forall fun _ ↦ Iff.rfl))]
    using hea

/-- The L² consequence retains the full modulo-null hypothesis. -/
theorem l2_separable (μ : MeasureTheory.Measure X) [SigmaFinite μ]
    (h : CountablyGeneratedModuloNull μ) : SeparableSpace (Lp ℂ 2 μ) := by
  let : MeasureTheory.IsSeparable μ := isSeparable_of_modulo_null μ h
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  infer_instance

end ANNS.Measure

namespace ANNS.ChapterI

variable {X : Type*} [MeasurableSpace X]

/-- I.6.21: complex L² is separable under countable generation modulo null sets. -/
theorem lemma_6_21 (μ : MeasureTheory.Measure X) [SigmaFinite μ]
    (h : Measure.CountablyGeneratedModuloNull μ) : SeparableSpace (Lp ℂ 2 μ) :=
  Measure.l2_separable μ h

/-- I.6.22: the countable measure-dense family used by the Appendix's indicator approximation. -/
theorem mini_6_22_measure_dense (μ : MeasureTheory.Measure X) [SigmaFinite μ]
    (h : Measure.CountablyGeneratedModuloNull μ) :
    ∃ A : Set (Set X), A.Countable ∧ μ.MeasureDense A := by
  let : MeasureTheory.IsSeparable μ := Measure.isSeparable_of_modulo_null μ h
  exact exists_countable_measureDense μ

/-- I.6.22: a countable dense set of equivalence classes of square-integrable complex functions. -/
theorem mini_6_22 (μ : MeasureTheory.Measure X) [SigmaFinite μ]
    (h : Measure.CountablyGeneratedModuloNull μ) :
    ∃ D : Set (Lp ℂ 2 μ), D.Countable ∧ Dense D := by
  let : SeparableSpace (Lp ℂ 2 μ) := lemma_6_21 μ h
  exact TopologicalSpace.exists_countable_dense _

end ANNS.ChapterI
