module

public import Oka.HyperNaturalMorse
public import Oka.AlternatingNumbers

/-! A nonnegative rank at each step gives every finite Euler inequality and, for finite support, additivity. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 139000
variable {v h c : ℕ → ℕ}

theorem morse_of_step (b : v 0 = h 0 + c 0)
    (e : ∀ i : ℕ, v (i+1) = h (i+1) + c i + c (i+1)) : NaturalMorse v h := by
  let t (i : ℤ) := if i < 0 then 0 else c i.toNat
  refine ⟨t,fun i l => ite_eq_left l,?_⟩
  intro i l
  obtain ⟨i,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
  cases i with
  | zero => simp [t,b]
  | succ i =>
    simp only [t,Int.toNat_natCast,Nat.cast_succ,add_sub_cancel_right]
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    simpa using e i

theorem NaturalMorse.total_eq (g : NaturalMorse v h) {k : ℕ} (z : ∀ i, k < i → v i = 0) :
    Curve.alternating h = Curve.alternating v := by
  have l : ∀ i ≥ k+1, h i = 0 :=
    fun i e => Nat.eq_zero_of_le_zero ((g.weak i).trans (z _ e).le)
  rw [Curve.alternating_eq l,Curve.alternating_eq (d := v) (m := k+1) (fun i e => z i e)]
  exact (g.euler k (z _ (by omega))).symm

theorem NaturalMorse.additive (g : NaturalMorse (fun i => v i + c i) h) {k : ℕ}
    (z : ∀ i, k < i → v i = 0) (u : ∀ i, k < i → c i = 0) :
    Curve.alternating h = Curve.alternating v + Curve.alternating c := by
  have r : ∀ i, k < i → v i + c i = 0 := fun i e => by rw [z i e,u i e,add_zero]
  rw [g.total_eq r,Curve.alternating_eq (m := k+1) (fun i e => r i e),
    Curve.alternating_eq (d := v) (m := k+1) (fun i e => z i e),
    Curve.alternating_eq (d := c) (m := k+1) (fun i e => u i e)]
  simp only [Nat.cast_add,mul_add,Finset.sum_add_distrib]
end Oka.Grauert.Hyper.Numeric
