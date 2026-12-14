module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring

/-! # I.8.27: periodic scalar differential operators and their symbols

The circle is represented by 2*pi-periodic functions of theta, as in I.8.25.
The operator uses actual iterated derivatives. The symbol convention excludes
powers of i, exactly as in ANNS equation (33).
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function
open scoped ContDiff

namespace ANNS.CircleOperators

theorem periodic_iteratedDeriv {f : ℝ → ℂ} {T : ℝ} (hf : Periodic f T) (n : ℕ) :
    Periodic (iteratedDeriv n f) T := by
  have he : (fun x ↦ f (x+T))=f := funext hf
  have h := iteratedDeriv_comp_add_const (n := n) (f := f) (s := T)
  rw [he] at h
  exact fun x ↦ (congrFun h x).symm

def applyOperator (m : ℕ) (a : Fin (m+1) → ℝ → ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ i : Fin (m+1),a i x*iteratedDeriv i.val f x

theorem iteratedDeriv_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n f) := by
  simpa only [iteratedDeriv_eq_iterate] using ContDiff.iterate_deriv n hf

theorem applyOperator_smooth (m : ℕ) (a : Fin (m+1) → ℝ → ℂ) (f : ℝ → ℂ)
    (ha : ∀ i,ContDiff ℝ ∞ (a i)) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (applyOperator m a f) :=
  ContDiff.sum (fun i _ ↦ (ha i).mul (iteratedDeriv_smooth hf i.val))

theorem applyOperator_periodic (m : ℕ) (a : Fin (m+1) → ℝ → ℂ) (f : ℝ → ℂ)
    (ha : ∀ i,Periodic (a i) (2*Real.pi)) (hf : Periodic f (2*Real.pi)) :
    Periodic (applyOperator m a f) (2*Real.pi) := by
  intro x
  apply Finset.sum_congr rfl
  intro i _
  rw [ha i x,periodic_iteratedDeriv hf i.val x]

def symbol (m : ℕ) (a : Fin (m+1) → ℝ → ℂ) (x ξ : ℝ) : ℂ :=
  (ξ : ℂ)^m*a (Fin.last m) x

theorem symbol_homogeneous (m : ℕ) (a : Fin (m+1) → ℝ → ℂ) (x ξ t : ℝ) :
    symbol m a x (t*ξ)=(t : ℂ)^m*symbol m a x ξ := by
  simp [symbol,mul_pow,mul_assoc]

theorem symbol_elliptic_iff (m : ℕ) (a : Fin (m+1) → ℝ → ℂ) (x : ℝ) :
    (∀ ξ : ℝ,ξ ≠ 0 → symbol m a x ξ ≠ 0) ↔ a (Fin.last m) x ≠ 0 := by
  constructor
  · intro h
    simpa [symbol] using h 1 one_ne_zero
  · intro ha ξ hξ
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hξ)) ha

theorem firstOrder_apply (G H f : ℝ → ℂ) (x : ℝ) :
    applyOperator 1 ![H,G] f x=G x*deriv f x+H x*f x := by
  simp [applyOperator,Fin.sum_univ_two,iteratedDeriv_zero,iteratedDeriv_one,add_comm]

theorem secondOrder_apply (F G H f : ℝ → ℂ) (x : ℝ) :
    applyOperator 2 ![H,G,F] f x=F x*iteratedDeriv 2 f x+G x*deriv f x+H x*f x := by
  simp [applyOperator,Fin.sum_univ_succ,iteratedDeriv_zero,iteratedDeriv_one]
  ring

theorem lowerOrder (G H f : ℝ → ℂ) : applyOperator 2 ![H,G,0] f=applyOperator 1 ![H,G] f := by
  funext x
  rw [secondOrder_apply,firstOrder_apply]
  simp

theorem firstOrder_symbol (G H : ℝ → ℂ) (x ξ : ℝ) :
    symbol 1 ![H,G] x ξ=(ξ : ℂ)*G x := by simp [symbol]

theorem secondOrder_symbol (F G H : ℝ → ℂ) (x ξ : ℝ) :
    symbol 2 ![H,G,F] x ξ=(ξ : ℂ)^2*F x := by simp [symbol]

end ANNS.CircleOperators
