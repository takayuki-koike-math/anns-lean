module

public import ANNS.ChapterI.ReverseTestDual

/-! # Contravariance of the algebraic test dual in geometric degrees -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace ANNS.ReverseTestDual

variable (n : ℕ) {C D : ℕ → Type*} [∀ j, AddCommGroup (C j)] [∀ j, Module ℂ (C j)]
    [∀ j, AddCommGroup (D j)] [∀ j, Module ℂ (D j)] (f : ∀ j, C j →ₗ[ℂ] D j)

def pull (p : ℕ) : Space n D p →ₗ[ℂ] Space n C p := (f (index n p)).dualMap

theorem atDegree_pull (p q : ℕ) (h : p+q=n) (T : Space n D p) :
    atDegree n C p q h (pull n f p T) = (atDegree n D p q h T).comp (f q) := by
  have hq := index_eq n p q h
  subst q
  rfl

theorem pull_d (δ : ∀ j, C j →ₗ[ℂ] C (j+1)) (ε : ∀ j, D j →ₗ[ℂ] D (j+1))
    (hf : ∀ j x, ε j (f j x)=f (j+1) (δ j x)) (p : ℕ) (T : Space n D p) :
    d n δ p (pull n f p T)=pull n f (p+1) (d n ε p T) := by
  by_cases hp : p < n
  · let q := n-(p+1)
    have h : p+q+1=n := by dsimp [q]; omega
    apply (atDegree n C (p+1) q (by omega)).injective
    rw [d_atDegree n δ p q h, atDegree_pull, atDegree_pull, d_atDegree n ε p q h]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, hf]
  · rw [d_eq_zero n δ _ (by omega), d_eq_zero n ε _ (by omega),
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

end ANNS.ReverseTestDual
