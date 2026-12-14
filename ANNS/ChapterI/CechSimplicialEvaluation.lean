module

public import ANNS.ChapterI.CechSimplicialComplex

/-! # Evaluation of Cech–simplicial cochains without dependent transports -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial BigOperators Classical

namespace ANNS.CechSimplicial

universe u v w
variable {X : SSet.{u}} {κ : Type v} (U : κ → X.Subcomplex)
    (F : Type w) [AddCommGroup F] [Module ℂ F]

theorem mem_intersection_iff {p q : ℕ} (t : Fin (q+1) → κ) (s : X _⦋p⦌) :
    s ∈ (intersection U t).obj _ ↔ ∀ i,s ∈ (U (t i)).obj _ := by
  simp [intersection]

def value {p q : ℕ} (c : Cochain U F p q) (t : Fin (q+1) → κ) (s : X _⦋p⦌) : F :=
  if h : s ∈ (intersection U t).obj _ then c t ⟨s,h⟩ else 0

omit [Module ℂ F] in
theorem value_of_mem {p q : ℕ} (c : Cochain U F p q) (t : Fin (q+1) → κ)
    (s : X _⦋p⦌) (hs : s ∈ (intersection U t).obj _) : value U F c t s=c t ⟨s,hs⟩ :=
  dite_eq_left hs

omit [Module ℂ F] in
theorem value_zero (p q : ℕ) (t : Fin (q+1) → κ) (s : X _⦋p⦌) :
    value U F (0 : Cochain U F p q) t s=0 := by simp [value]

theorem coboundary_value (p q : ℕ) (c : Cochain U F p q) (t : Fin (q+2) → κ)
    (s : X _⦋p⦌) (hs : s ∈ (intersection U t).obj _) :
    value U F (coboundary U F p q c) t s=
      ∑ i : Fin (q+2),(-1 : ℤ)^i.val • value U F c (t ∘ i.succAbove) s := by
  rw [value_of_mem U F _ _ _ hs,coboundary_apply]
  simp only [Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [value_of_mem U F _ _ _ (intersection_le U i.succAbove t _ hs)]
  rfl

theorem cons_membership {p q : ℕ} (i : κ) (t : Fin (q+1) → κ)
    (s : X _⦋p⦌) (hi : s ∈ (U i).obj _) (ht : s ∈ (intersection U t).obj _) :
    s ∈ (intersection U (Matrix.vecCons i t)).obj _ := by
  apply (mem_intersection_iff U _ _).mpr
  intro j
  exact Fin.cases hi (fun k ↦ (mem_intersection_iff U t s).mp ht k) j

theorem closed_cons_identity (p q : ℕ) (c : Cochain U F p (q+1))
    (hc : coboundary U F p (q+1) c=0) (t : Fin (q+2) → κ) (s : X _⦋p⦌)
    (ht : s ∈ (intersection U t).obj _) (i : κ) (hi : s ∈ (U i).obj _) :
    (∑ j : Fin (q+2),(-1 : ℤ)^j.val •
      value U F c (Matrix.vecCons i (t ∘ j.succAbove)) s)=value U F c t s := by
  have hz := congrArg (fun a : Cochain U F p (q+2) ↦ value U F a (Matrix.vecCons i t) s) hc
  rw [coboundary_value U F p (q+1) c _ s (cons_membership U i t s hi ht),
    Fin.sum_univ_succ,value_zero] at hz
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_smul,
    neg_one_smul,smul_neg,Finset.sum_neg_distrib] at hz
  have hzero : Matrix.vecCons i t ∘ (0 : Fin (q+3)).succAbove=t := rfl
  rw [hzero] at hz
  have htail : (∑ j : Fin (q+2),(-1 : ℤ)^j.val •
      value U F c (Matrix.vecCons i t ∘ j.succ.succAbove) s)=
      ∑ j : Fin (q+2),(-1 : ℤ)^j.val •
        value U F c (Matrix.vecCons i (t ∘ j.succAbove)) s := by
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun a : F ↦ (-1 : ℤ)^j.val • a)
      (congrArg (fun r : Fin (q+2) → κ ↦ value U F c r s)
        (Fin.cons_comp_succ_succAbove i t j))
  rw [htail] at hz
  exact (sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hz)).symm

end ANNS.CechSimplicial
