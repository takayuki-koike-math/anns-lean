module

public import ANNS.ChapterI.ScalarExteriorProduct
public import ANNS.ChapterI.ExteriorTripleProduct

/-! # Commutativity with signs and associativity for actual smooth scalar forms
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function

namespace ANNS.ScalarExteriorProduct
open Equiv

open ExteriorPairing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q r : ℕ}

theorem wedge_eq_algebraic (a : Form E ℂ (Fin p)) (b : Form E ℂ (Fin q)) :
    (wedge a b).toAlternatingMap =
      ExteriorProduct.wedgeFinLM (LinearMap.mul ℝ ℂ) a.toAlternatingMap b.toAlternatingMap := by
  ext v
  change wedge a b v=ExteriorProduct.wedge (LinearMap.mul ℝ ℂ) a.toAlternatingMap
    b.toAlternatingMap (v ∘ finSumFinEquiv)
  rw [wedge_apply,ExteriorProduct.wedge_apply]
  apply Finset.sum_congr rfl
  intro σ _
  apply congrArg (fun z : ℂ ↦ σ.out.sign • z)
  exact mul_comm _ _

theorem wedge_comm (a : Form E ℂ (Fin p)) (b : Form E ℂ (Fin q)) (v : Fin (p+q) → E) :
    wedge a b v=(-1 : ℂ)^(p*q)*wedge b a (v ∘ finCongr (Nat.add_comm q p)) := by
  have h := ExteriorProduct.wedgeFin_flip (LinearMap.mul ℝ ℂ) a.toAlternatingMap b.toAlternatingMap
  have hf : (LinearMap.mul ℝ ℂ).flip=LinearMap.mul ℝ ℂ := by
    ext x y
    exact mul_comm _ _
  rw [hf,← wedge_eq_algebraic,← wedge_eq_algebraic] at h
  have hh := congrArg (fun m ↦ m v) h
  simp only [smul_apply,AlternatingMap.domDomCongr_apply,zsmul_eq_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_one] at hh
  exact hh

theorem wedge_assoc (a : Form E ℂ (Fin p)) (b : Form E ℂ (Fin q)) (c : Form E ℂ (Fin r))
    (v : Fin (p+q+r) → E) :
    wedge (wedge a b) c v=wedge a (wedge b c) (v ∘ finCongr (Nat.add_assoc p q r).symm) := by
  have h := ExteriorProduct.wedgeFin_assoc (LinearMap.mul ℝ ℂ) (LinearMap.mul ℝ ℂ)
    (LinearMap.mul ℝ ℂ) (LinearMap.mul ℝ ℂ) (fun x y z ↦ mul_assoc x y z)
    a.toAlternatingMap b.toAlternatingMap c.toAlternatingMap
  rw [← wedge_eq_algebraic,← wedge_eq_algebraic,← wedge_eq_algebraic,← wedge_eq_algebraic] at h
  exact congrArg (fun m ↦ m v) h

theorem sign_cancel (m : ℕ) (z : ℂ) :
    (-1 : ℂ)^m*((-1 : ℂ)^m*z)=z := by
  rw [← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

end ANNS.ScalarExteriorProduct
