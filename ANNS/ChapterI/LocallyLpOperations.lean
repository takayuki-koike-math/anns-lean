module

public import ANNS.ChapterI.LocallyLp
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Continuous transition matrices preserve local Lp, toward ANNS I.8.15 -/

@[expose] public section
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace ANNS.LocalLp

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {p : ℝ≥0∞} {U : Set X}

theorem On.mul {a f : X → ℂ} (ha : On a ∞ μ U) (hf : On f p μ U) :
    On (fun x ↦ a x * f x) p μ U := by
  intro x hx
  obtain ⟨W,hW,haW⟩ := ha x hx
  obtain ⟨Z,hZ,hfZ⟩ := hf x hx
  refine ⟨W ∩ Z,inter_mem hW hZ,?_⟩
  exact (MemLp.mono_measure (Measure.restrict_mono inter_subset_left le_rfl) haW).mul
    (MemLp.mono_measure (Measure.restrict_mono inter_subset_right le_rfl) hfZ)

theorem on_finset_sum {ι : Type*} (s : Finset ι) (f : ι → X → ℂ)
    (hf : ∀ i ∈ s, On (f i) p μ U) : On (∑ i ∈ s,f i) p μ U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (on_zero (X := X) (F := ℂ) (p := p) (μ := μ) (U := U))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

variable [LocallyCompactSpace X] [T2Space X] [OpensMeasurableSpace X]

/-- Continuous coefficients are locally essentially bounded, with no finiteness assumption on μ. -/
theorem on_top_of_continuousOn {F : Type*} [NormedAddCommGroup F] {a : X → F}
    (hU : IsOpen U) (ha : ContinuousOn a U) : On a ∞ μ U := by
  apply (on_iff_compact hU).mpr
  intro K hKU hK
  obtain ⟨c,hc⟩ := hK.exists_bound_of_continuousOn (ha.mono hKU)
  apply memLp_top_of_bound ((ha.mono hKU).aestronglyMeasurable_of_isCompact hK hK.measurableSet) c
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact hc x hx

theorem On.mul_continuousOn {a f : X → ℂ} (hf : On f p μ U)
    (hU : IsOpen U) (ha : ContinuousOn a U) : On (fun x ↦ a x * f x) p μ U :=
  (on_top_of_continuousOn hU ha).mul hf

/-- Every row of a continuous finite transition matrix preserves local Lp. -/
theorem on_matrix {r s : ℕ} (A : X → Matrix (Fin s) (Fin r) ℂ)
    (f : Fin r → X → ℂ) (hU : IsOpen U) (hA : ∀ j i, ContinuousOn (fun x ↦ A x j i) U)
    (hf : ∀ i, On (f i) p μ U) (j : Fin s) :
    On (fun x ↦ ∑ i,A x j i * f i x) p μ U := by
  have he : (fun x ↦ ∑ i,A x j i * f i x) = ∑ i,fun x ↦ A x j i * f i x := by
    funext x
    simp only [Finset.sum_apply]
  rw [he]
  exact on_finset_sum Finset.univ (fun i x ↦ A x j i * f i x)
    (fun i _ ↦ (hf i).mul_continuousOn hU (hA j i))

end ANNS.LocalLp
