module

public import ANNS.ChapterI.ExteriorTestDerivative

/-! # The alternating cofactor formula for an affine simplex face

Subtracting the first vector from all remaining vectors leaves an alternating
evaluation unchanged. Homogeneous coordinates then give the signed affine
boundary formula in every dimension.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function

namespace ANNS.AlternatingAffine

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

theorem subtract_first (a : E [⋀^Fin (n+1)]→ₗ[ℝ] F) (w : E) (v : Fin n → E) :
    a (Fin.cons w (fun j ↦ v j-w))=a (Fin.cons w v) := by
  classical
  have H (s : Finset (Fin n)) :
      a (Fin.cons w (fun j ↦ if j ∈ s then v j-w else v j))=a (Fin.cons w v) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let z : Fin (n+1) → E := Fin.cons w (fun j ↦ if j ∈ s then v j-w else v j)
      have hz : z i.succ=v i := by simp [z,hi]
      have he : Fin.cons w (fun j ↦ if j ∈ insert i s then v j-w else v j)=
          Function.update z i.succ (v i-w) := by
        funext j
        cases j using Fin.cases with
        | zero => simp [z,Ne.symm i.succ_ne_zero]
        | succ j =>
          by_cases hji : j=i
          · subst j; simp [z]
          · simp [z,hji]
      rw [he,a.map_update_sub,← hz,Function.update_eq_self]
      have hw : a (Function.update z i.succ w)=0 :=
        a.map_eq_zero_of_eq _ (by simp [z,Ne.symm i.succ_ne_zero]) i.succ_ne_zero
      rw [hw,sub_zero]
      exact ih
  simpa using H Finset.univ

def homogeneous (η : E [⋀^Fin n]→L[ℝ] F) : (ℝ × E) [⋀^Fin (n+1)]→L[ℝ] F :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousLinearMap.fst ℝ ℝ E).smulRight
      (η.compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ E)))

theorem homogeneous_apply (η : E [⋀^Fin n]→L[ℝ] F) (v : Fin (n+1) → ℝ × E) :
    homogeneous η v=∑ i : Fin (n+1),((-1 : ℤ)^i.val) • (v i).1 •
      η (fun j ↦ (v (i.succAbove j)).2) := by
  rw [homogeneous,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rfl

theorem homogeneous_cons (η : E [⋀^Fin n]→L[ℝ] F) (w : E) (v : Fin n → E) :
    homogeneous η (Fin.cons (1,w) (fun j ↦ (0,v j)))=η v := by
  rw [homogeneous_apply,Fin.sum_univ_succ]
  simp

theorem affine_cofactor (η : E [⋀^Fin n]→L[ℝ] F) (v : Fin (n+1) → E) :
    η (fun j ↦ v j.succ-v 0)=
      ∑ i : Fin (n+1),((-1 : ℤ)^i.val) • η (i.removeNth v) := by
  have H := subtract_first (homogeneous η).toAlternatingMap (1,v 0)
    (fun j ↦ ((1 : ℝ),v j.succ))
  have hl : Fin.cons ((1 : ℝ),v 0) (fun j ↦ ((1 : ℝ),v j.succ)-((1 : ℝ),v 0))=
      (Fin.cons ((1 : ℝ),v 0) (fun j ↦ ((0 : ℝ),v j.succ-v 0)) : Fin (n+1) → ℝ × E) := by
    congr 1
    funext j
    simp
  have hr : Fin.cons ((1 : ℝ),v 0) (fun j ↦ ((1 : ℝ),v j.succ))=(fun j ↦ ((1 : ℝ),v j)) := by
    funext j
    cases j using Fin.cases <;> rfl
  change homogeneous η _=homogeneous η _ at H
  rw [hl,hr,homogeneous_cons,homogeneous_apply] at H
  calc
    _=∑ i : Fin (n+1),((-1 : ℤ)^i.val) • η (fun j ↦ v (i.succAbove j)) := by
      simpa only [one_smul] using H
    _=_ := by
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg (fun z : F ↦ ((-1 : ℤ)^i.val) • z)
      apply congrArg η
      funext j
      rfl

end ANNS.AlternatingAffine
