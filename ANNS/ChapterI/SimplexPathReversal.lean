module

public import ANNS.ChapterI.SimplexReparametrization

/-! # Reversing an actual parametrized path reverses its current

The parameter change is x ↦ 1 - x on the one-dimensional standard simplex.
Its image and negative Jacobian are proved explicitly.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology MeasureTheory
open scoped ContDiff

namespace ANNS.SmoothSimplexCurrents

def reverseParameter : (Fin 1 → ℝ) ≃ₜ (Fin 1 → ℝ) where
  toFun x := 1-x
  invFun x := 1-x
  left_inv x := by ext i; change 1-(1-x i)=x i; ring
  right_inv x := by ext i; change 1-(1-x i)=x i; ring
  continuous_toFun := continuous_const.sub continuous_id
  continuous_invFun := continuous_const.sub continuous_id

theorem simplex_one (x : Fin 1 → ℝ) :
    x ∈ SimplexCurrents.simplex 1 ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by
  simp [SimplexCurrents.simplex,Fin.forall_fin_one]

theorem reverseParameter_mem {x : Fin 1 → ℝ} (hx : x ∈ SimplexCurrents.simplex 1) :
    reverseParameter x ∈ SimplexCurrents.simplex 1 := by
  rw [simplex_one] at hx ⊢
  change 0 ≤ 1-x 0 ∧ 1-x 0 ≤ 1
  constructor <;> linarith

def reverseInterval : Reparametrization 1 where
  change := reverseParameter.toOpenPartialHomeomorph
  smooth := by
    apply ContDiff.contDiffOn
    change ContDiff ℝ ∞ (fun x : Fin 1 → ℝ ↦ 1-x)
    fun_prop
  contains := subset_univ _
  image_eq := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact reverseParameter_mem hy
    · intro hx
      exact ⟨reverseParameter x,reverseParameter_mem hx,reverseParameter.apply_symm_apply x⟩

theorem reverseInterval_negative (x : Fin 1 → ℝ) :
    (fderiv ℝ reverseInterval.change x).det < 0 := by
  change (fderiv ℝ (fun y : Fin 1 → ℝ ↦ 1-y) x).det < 0
  rw [fderiv_const_sub]
  change (-fderiv ℝ (id : (Fin 1 → ℝ) → (Fin 1 → ℝ)) x).det < 0
  rw [fderiv_id]
  change LinearMap.det (-(LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))) < 0
  rw [← neg_one_smul ℝ (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)),LinearMap.det_smul]
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem current_reverse_path (σ : NearSimplex E 1) :
    current (reparametrize σ reverseInterval)=-current σ :=
  current_reparametrize_negative σ reverseInterval (fun x _ ↦ reverseInterval_negative x)

end ANNS.SmoothSimplexCurrents
