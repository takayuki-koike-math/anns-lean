module

public import ANNS.ChapterI.SimplexFaceGeometry

/-! # Barycentric coordinates and the actual simplex face identities

The previously constructed affine faces insert a zero barycentric coordinate.
This identifies their twofold compositions, including the slanted face.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function

namespace ANNS.SimplexCurrents
open BoxFormStokes

theorem insertNth_twice {α : Type*} {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1))
    (a b : α) (v : Fin n → α) :
    i.insertNth (α := fun _ ↦ α) a (j.insertNth (α := fun _ ↦ α) b v)=
      (i.succAbove j).insertNth (α := fun _ ↦ α) b
        ((j.predAbove i).insertNth (α := fun _ ↦ α) a v) := by
  funext k
  induction k using i.succAboveCases with
  | x =>
    rw [Fin.insertNth_apply_same]
    have he := Fin.insertNth_apply_succAbove (α := fun _ ↦ α) (i.succAbove j) b
      ((j.predAbove i).insertNth (α := fun _ ↦ α) a v) (j.predAbove i)
    rw [Fin.succAbove_succAbove_predAbove,Fin.insertNth_apply_same] at he
    exact he.symm
  | p k =>
    rw [Fin.insertNth_apply_succAbove]
    induction k using j.succAboveCases with
    | x => simp only [Fin.insertNth_apply_same]
    | p k =>
      rw [Fin.insertNth_apply_succAbove,← Fin.succAbove_succAbove_succAbove_predAbove i j k,
        Fin.insertNth_apply_succAbove,Fin.insertNth_apply_succAbove]

theorem sum_insert_zero {n : ℕ} (i : Fin (n+1)) (y : Fin n → ℝ) :
    (∑ j,i.insertNth (α := fun _ ↦ ℝ) 0 y j)=∑ j,y j := by
  rw [Fin.sum_univ_succAbove _ i]
  simp

def barycentric (n : ℕ) (y : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons (height n y) y

theorem barycentric_injective (n : ℕ) : Injective (barycentric n) := by
  intro y z h
  funext i
  exact congrFun h i.succ

theorem barycentric_sum (n : ℕ) (y : Fin n → ℝ) : (∑ j,barycentric n y j)=1 := by
  simp [barycentric,Fin.sum_univ_succ,height]

theorem barycentric_face (n : ℕ) (j : Fin (n+2)) (y : Fin n → ℝ) :
    barycentric (n+1) (face n j y)=j.insertNth (α := fun _ ↦ ℝ) 0 (barycentric n y) := by
  cases j using Fin.cases with
  | zero =>
    rw [face,Fin.cases_zero,Fin.insertNth_zero']
    change Fin.cons (α := fun _ ↦ ℝ) (height (n+1) (slantedFace n y)) (slantedFace n y)=
      Fin.cons (α := fun _ ↦ ℝ) 0 (barycentric n y)
    have hz : height (n+1) (slantedFace n y)=0 := by
      change 1-(∑ i,barycentric n y i)=0
      rw [barycentric_sum,sub_self]
    rw [hz]
    rfl
  | succ j =>
    change Fin.cons (α := fun _ ↦ ℝ) (height (n+1) (j.insertNth (α := fun _ ↦ ℝ) 0 y))
      (j.insertNth (α := fun _ ↦ ℝ) 0 y)=
      j.succ.insertNth (α := fun _ ↦ ℝ) 0 (Fin.cons (α := fun _ ↦ ℝ) (height n y) y)
    rw [Fin.insertNth_succ_cons]
    congr 1
    unfold height
    rw [sum_insert_zero]

theorem face_comp_exchange (n : ℕ) (i : Fin (n+3)) (j : Fin (n+2)) :
    face (n+1) i ∘ face n j=
      face (n+1) (i.succAbove j) ∘ face n (j.predAbove i) := by
  funext y
  apply barycentric_injective (n+2)
  simp only [Function.comp_apply,barycentric_face]
  exact insertNth_twice i j 0 0 (barycentric n y)

theorem face_comp_ordered (n : ℕ) (i : Fin (n+2)) (j : Fin (n+3)) (h : j.val ≤ i.val) :
    face (n+1) j ∘ face n i=
      face (n+1) i.succ ∘ face n (j.castLT (lt_of_le_of_lt h i.isLt)) := by
  rw [face_comp_exchange]
  have hij : j ≤ i.castSucc := h
  rw [Fin.succAbove_of_le_castSucc _ _ hij,Fin.predAbove_of_le_castSucc _ _ hij]
  rfl

end ANNS.SimplexCurrents
