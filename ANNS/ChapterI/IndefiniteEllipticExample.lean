module

public import ANNS.ChapterI.CircleDifferentialOperators
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-! # I.8.28: an elliptic second-order operator which is not strongly elliptic

The operator is diag(d²/dtheta²,-d²/dtheta²) on periodic C²-valued functions.
Its actual principal symbol is invertible for every nonzero real covector.
The strong-ellipticity inequality fails already at the first unit vector.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function
open scoped ContDiff InnerProductSpace

namespace ANNS.IndefiniteElliptic

abbrev Fiber := Fin 2 → ℂ

def sign (i : Fin 2) : ℂ := if i=0 then 1 else -1

def operator (f : ℝ → Fiber) (x : ℝ) : Fiber :=
  fun i ↦ sign i*iteratedDeriv 2 (fun t ↦ f t i) x

theorem operator_periodic (f : ℝ → Fiber) (hf : Periodic f (2*Real.pi)) :
    Periodic (operator f) (2*Real.pi) := by
  intro x
  funext i
  have hfi : Periodic (fun t ↦ f t i) (2*Real.pi) := fun t ↦ congrFun (hf t) i
  exact congrArg (sign i * ·) (CircleOperators.periodic_iteratedDeriv hfi 2 x)

theorem operator_component (f : ℝ → Fiber) (x : ℝ) (i : Fin 2) :
    operator f x i=CircleOperators.applyOperator 2 ![0,0,fun _ ↦ sign i] (fun t ↦ f t i) x := by
  rw [CircleOperators.secondOrder_apply]
  simp [operator]

def diagonal (a : Fiber) : Module.End ℂ Fiber :=
  LinearMap.pi (fun i ↦ a i • LinearMap.proj i)

theorem diagonal_apply (a v : Fiber) (i : Fin 2) : diagonal a v i=a i*v i := rfl

theorem diagonal_bijective (a : Fiber) (ha : ∀ i,a i ≠ 0) : Bijective (diagonal a) := by
  constructor
  · intro v w h
    funext i
    exact mul_left_cancel₀ (ha i) (congrFun h i)
  · intro w
    refine ⟨fun i ↦ (a i)⁻¹*w i,?_⟩
    funext i
    exact mul_inv_cancel_left₀ (ha i) (w i)

def symbol (ξ : ℝ) : Module.End ℂ Fiber := diagonal (fun i ↦ (ξ : ℂ)^2*sign i)

theorem symbol_component (ξ : ℝ) (i : Fin 2) :
    CircleOperators.symbol 2 ![0,0,fun _ ↦ sign i] 0 ξ=(ξ : ℂ)^2*sign i := by
  rw [CircleOperators.secondOrder_symbol]

theorem symbol_elliptic {ξ : ℝ} (hξ : ξ ≠ 0) : Bijective (symbol ξ) := by
  apply diagonal_bijective
  intro i
  apply mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hξ))
  by_cases hi : i=0 <;> simp [sign,hi]

/-- Re of the standard Hermitian pairing (sigma v,v), in ANNS's convention. -/
def energy (ξ : ℝ) (v : Fiber) : ℝ :=
  ∑ i : Fin 2,((starRingEnd ℂ) (v i)*(symbol ξ v i)).re

def unit : Fiber := Pi.single 0 1

theorem unit_ne_zero : unit ≠ 0 := by
  intro h
  have h₀ := congrFun h 0
  norm_num [unit] at h₀

theorem unit_energy : energy 1 unit=1 := by
  simp [energy,Fin.sum_univ_two,unit,symbol,diagonal_apply,sign]

theorem unit_normSq : (∑ i : Fin 2,‖unit i‖^2)=1 := by
  simp [Fin.sum_univ_two,unit]

/-- In order two the sign in strong ellipticity is -1. -/
theorem not_stronglyElliptic : ¬ ∃ c : ℝ,0 < c ∧
    ∀ ξ : ℝ,ξ ≠ 0 → ∀ v : Fiber,v ≠ 0 →
      c*|ξ|^2*(∑ i : Fin 2,‖v i‖^2) ≤ -energy ξ v := by
  rintro ⟨c,hc,h⟩
  have hu := h 1 one_ne_zero unit unit_ne_zero
  rw [unit_energy,unit_normSq] at hu
  norm_num at hu
  linarith

end ANNS.IndefiniteElliptic
