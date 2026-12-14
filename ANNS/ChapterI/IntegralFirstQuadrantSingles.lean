module

public import ANNS.ChapterI.IntegralFirstQuadrantTranspose

/-! # Linear summand inclusions into the explicit total complex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ANNS.Integral.FirstQuadrant

variable (C : ℕ → ℕ → Type*) [∀ p q,AddCommGroup (C p q)]

def singleLM (p q : ℕ) : C p q →ₗ[ℤ] Ambient C where
  toFun := single C p q
  map_add' x y := by
    classical
    funext i j
    by_cases hi : i=p
    · subst i
      by_cases hj : j=q
      · subst j; simp [single]
      · simp [single,hj]
    · simp [single,hi]
  map_smul' z x := by
    classical
    funext i j
    by_cases hi : i=p
    · subst i
      by_cases hj : j=q
      · subst j; simp [single]
      · simp [single,hj]
    · simp [single,hi]

theorem single_zero (p q : ℕ) : single C p q 0=0 := (singleLM C p q).map_zero
theorem single_neg (p q : ℕ) (x : C p q) : single C p q (-x)=-single C p q x :=
  (singleLM C p q).map_neg x

theorem flip_single (p q : ℕ) (x : C p q) :
    flip C (single C p q x)=single (fun p q ↦ C q p) q p x := by
  classical
  funext i j
  by_cases hi : i=q
  · subst i
    by_cases hj : j=p
    · subst j; simp [flip,single]
    · simp [flip,single,hj]
  · by_cases hj : j=p
    · subst j; simp [flip,single,hi]
    · simp [flip,single,hi,hj]

end ANNS.Integral.FirstQuadrant
