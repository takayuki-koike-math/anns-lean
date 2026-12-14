module

public import ANNS.ChapterI.SimplexCurrents
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.BigOperators.Fin

/-! # Fubini slices of the actual standard simplex

Every coordinate direction gives a fiber interval from zero to one minus the
sum of the remaining coordinates. The integral formula is derived from a
measure-preserving coordinate split and Fubini, with no geometric input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.SimplexCurrents

def height (n : ℕ) (y : Fin n → ℝ) : ℝ := 1-∑ j,y j

theorem mem_simplex_insertNth (n : ℕ) (i : Fin (n+1)) (t : ℝ) (y : Fin n → ℝ) :
    i.insertNth t y ∈ simplex (n+1) ↔ y ∈ simplex n ∧ t ∈ Icc 0 (height n y) := by
  change ((∀ j,0 ≤ i.insertNth (α := fun _ ↦ ℝ) t y j) ∧
    ∑ j,i.insertNth (α := fun _ ↦ ℝ) t y j ≤ 1) ↔ _
  rw [Fin.sum_univ_succAbove _ i]
  simp only [i.forall_iff_succAbove,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  change ((0 ≤ t ∧ ∀ j,0 ≤ y j) ∧ t+∑ j,y j ≤ 1) ↔
    ((∀ j,0 ≤ y j) ∧ ∑ j,y j ≤ 1) ∧ (0 ≤ t ∧ t ≤ 1-∑ j,y j)
  constructor
  · rintro ⟨⟨ht,hy⟩,hs⟩
    exact ⟨⟨hy,by linarith⟩,ht,by linarith⟩
  · rintro ⟨⟨hy,_⟩,ht,hs⟩
    exact ⟨⟨ht,hy⟩,by linarith⟩

theorem height_nonneg (n : ℕ) {y : Fin n → ℝ} (hy : y ∈ simplex n) : 0 ≤ height n y :=
  sub_nonneg.mpr hy.2

theorem indicator_insertNth (n : ℕ) (i : Fin (n+1)) (F : (Fin (n+1) → ℝ) → ℂ)
    (t : ℝ) (y : Fin n → ℝ) :
    (simplex (n+1)).indicator F (i.insertNth t y)=
      (simplex n).indicator (fun z ↦ (Icc 0 (height n z)).indicator
        (fun s ↦ F (i.insertNth s z)) t) y := by
  classical
  by_cases hy : y ∈ simplex n
  · by_cases ht : t ∈ Icc 0 (height n y)
    · rw [indicator_of_mem ((mem_simplex_insertNth n i t y).mpr ⟨hy,ht⟩),
        indicator_of_mem hy,indicator_of_mem ht]
    · have hn : i.insertNth t y ∉ simplex (n+1) := fun h ↦ ht ((mem_simplex_insertNth n i t y).mp h).2
      rw [indicator_of_notMem hn,indicator_of_mem hy,indicator_of_notMem ht]
  · have hn : i.insertNth t y ∉ simplex (n+1) := fun h ↦ hy ((mem_simplex_insertNth n i t y).mp h).1
    rw [indicator_of_notMem hn,indicator_of_notMem hy]

theorem integral_slice (n : ℕ) (i : Fin (n+1)) (F : (Fin (n+1) → ℝ) → ℂ)
    (hF : IntegrableOn F (simplex (n+1))) :
    (∫ x in simplex (n+1),F x)=
      ∫ y in simplex n,∫ t in Icc 0 (height n y),F (i.insertNth t y) := by
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) i).symm _
  have hi := hF.integrable_indicator (simplex_isCompact (n+1)).measurableSet
  have hp := hem.integrable_comp_of_integrable hi
  rw [Measure.volume_eq_prod] at hp
  calc
    (∫ x in simplex (n+1),F x)=∫ x,(simplex (n+1)).indicator F x :=
      (integral_indicator (simplex_isCompact (n+1)).measurableSet).symm
    _=∫ z : ℝ × (Fin n → ℝ),(simplex (n+1)).indicator F (e z) :=
      (hem.integral_comp e.measurableEmbedding _).symm
    _=∫ y : Fin n → ℝ,∫ t : ℝ,(simplex (n+1)).indicator F (i.insertNth t y) := by
      rw [Measure.volume_eq_prod]
      exact integral_prod_symm _ hp
    _=∫ y,(simplex n).indicator (fun y ↦ ∫ t in Icc 0 (height n y),F (i.insertNth t y)) y := by
      apply integral_congr_ae
      filter_upwards [] with y
      simp_rw [indicator_insertNth]
      by_cases hy : y ∈ simplex n
      · simp only [indicator_of_mem hy]
        exact integral_indicator measurableSet_Icc
      · simp only [indicator_of_notMem hy,integral_zero]
    _=∫ y in simplex n,∫ t in Icc 0 (height n y),F (i.insertNth t y) :=
      integral_indicator (simplex_isCompact n).measurableSet

end ANNS.SimplexCurrents
