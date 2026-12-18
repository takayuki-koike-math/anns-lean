module

public import Oka.HyperMorse

/-! Morse inequalities in the usual convention for nonnegative cohomological degrees. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 139000
variable (n : ℕ) (v h : ℕ → ℕ)

def alternating : ℤ := ∑ i ∈ Finset.range (n+1), (-1 : ℤ)^i * (v i : ℤ)

theorem sign_nat : sign n = (-1 : ℤ)^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.cast_succ,sign_step,ih,pow_succ,mul_neg_one]

theorem cast_euler : euler 0 n (fun i => v i.toNat) = alternating n v := by
  unfold euler alternating
  refine Finset.sum_bij' (fun i _ => i.toNat) (fun i _ => (i : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact Finset.mem_range.mpr (by omega)
  · intro i hi
    rw [Finset.mem_range] at hi
    exact Finset.mem_Icc.mpr (by omega)
  · intro i hi
    rw [Finset.mem_Icc] at hi
    omega
  · intro i _
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [← sign_nat,Int.toNat_of_nonneg hi.1]

def NaturalMorse : Prop := Morse 0 (fun i => v i.toNat) (fun i => h i.toNat)

variable {v h} (g : NaturalMorse v h)
include g

theorem NaturalMorse.weak : h n ≤ v n := by
  simpa using Morse.weak g (Int.natCast_nonneg n)

theorem NaturalMorse.strong :
    (-1 : ℤ)^n * alternating n h ≤ (-1 : ℤ)^n * alternating n v := by
  have b := Morse.strong g n
  unfold partialEuler at b
  rwa [cast_euler,cast_euler,sign_nat] at b

theorem NaturalMorse.euler (z : v (n+1) = 0) : alternating n v = alternating n h := by
  rw [← cast_euler,← cast_euler]
  apply Morse.euler g
  simpa using z
end Oka.Grauert.Hyper.Numeric
