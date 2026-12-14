module

public import ANNS.ChapterI.SimplexVertexReflection

/-! # Matching the coordinate parametrizations of the single slanted face -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory

namespace ANNS.SimplexCurrents

theorem simplex_perm_iff (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    (x ∘ σ) ∈ simplex n ↔ x ∈ simplex n := by
  constructor
  · intro hx
    refine ⟨fun j ↦ ?_,?_⟩
    · simpa using hx.1 (σ.symm j)
    · simpa only [Function.comp_def,Equiv.sum_comp σ x] using hx.2
  · intro hx
    refine ⟨fun j ↦ hx.1 (σ j),?_⟩
    simpa only [Function.comp_def,Equiv.sum_comp σ x] using hx.2

theorem integral_simplex_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (F : (Fin n → ℝ) → ℂ) :
    (∫ x in simplex n,F (x ∘ σ))=∫ x in simplex n,F x := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm
  have he := volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm
  have H := he.integral_comp e.measurableEmbedding ((simplex n).indicator F)
  have hfun : (fun x ↦ (simplex n).indicator F (e x))=
      (simplex n).indicator (fun x ↦ F (x ∘ σ)) := by
    funext x
    have heq : e x=x ∘ σ := by
      ext j
      simp [e,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
    rw [heq]
    by_cases hx : x ∈ simplex n
    · rw [indicator_of_mem hx,indicator_of_mem ((simplex_perm_iff n σ x).mpr hx)]
    · rw [indicator_of_notMem hx,indicator_of_notMem (fun h ↦ hx ((simplex_perm_iff n σ x).mp h))]
  rw [hfun,integral_indicator (simplex_isCompact n).measurableSet,
    integral_indicator (simplex_isCompact n).measurableSet] at H
  exact H

def upperFace (n : ℕ) (i : Fin (n+1)) (y : Fin n → ℝ) : Fin (n+1) → ℝ :=
  i.insertNth (height n y) y

def slantedFace (n : ℕ) (y : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons (height n y) y

theorem upperFace_zero (n : ℕ) : upperFace n 0=slantedFace n := by
  funext y j
  cases j using Fin.cases <;> simp [upperFace,slantedFace]

theorem height_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (y : Fin n → ℝ) :
    height n (y ∘ σ)=height n y := by
  simp only [height,Function.comp_def,Equiv.sum_comp σ y]

theorem slantedFace_reflection (n : ℕ) (i : Fin n) (y : Fin n → ℝ) :
    slantedFace n (vertexReflection n i y)=slantedFace n y ∘ Equiv.swap 0 i.succ := by
  funext j
  cases j using Fin.cases with
  | zero => simp [slantedFace,height_vertexReflection]
  | succ j =>
    by_cases hj : j=i
    · subst j
      simp [slantedFace,vertexReflection]
    · have hji : j.succ ≠ i.succ := (Fin.succ_injective _).ne hj
      simp [slantedFace,vertexReflection,hj,Equiv.swap_apply_of_ne_of_ne j.succ_ne_zero hji]

theorem upperFace_succ (n : ℕ) (i : Fin n) (y : Fin n → ℝ) :
    upperFace n i.succ y=slantedFace n (vertexReflection n i (y ∘ i.cycleRange)) := by
  have H : upperFace n i.succ y ∘ Equiv.swap 0 i.succ=slantedFace n (y ∘ i.cycleRange) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [upperFace,slantedFace,height_perm]
    | succ j =>
      change i.succ.insertNth (α := fun _ ↦ ℝ) (height n y) y (Equiv.swap 0 i.succ j.succ)=_
      rw [← Fin.succAbove_cycleRange,Fin.insertNth_apply_succAbove]
      rfl
  rw [slantedFace_reflection,← H]
  funext j
  simp

theorem integral_upperFace (n : ℕ) (i : Fin (n+1)) (F : (Fin (n+1) → ℝ) → ℂ) :
    (∫ y in simplex n,F (upperFace n i y))=∫ y in simplex n,F (slantedFace n y) := by
  cases i using Fin.cases with
  | zero => rw [upperFace_zero]
  | succ i =>
    simp_rw [upperFace_succ]
    rw [integral_simplex_perm n i.cycleRange
      (fun y ↦ F (slantedFace n (vertexReflection n i y)))]
    exact integral_vertexReflection n i (fun y ↦ F (slantedFace n y))

end ANNS.SimplexCurrents
