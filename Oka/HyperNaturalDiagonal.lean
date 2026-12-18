module

public import Oka.HyperDiagonalEuler
public import Oka.AlternatingNumbers

/-! Nonnegative diagonals and sums written with powers of minus one. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 139000
variable (V : ℕ → ℕ → ℕ) (n : ℕ)

def natSum := ∑ j ∈ Finset.range (n+1), V j (n-j)

theorem natInterval {B : Type*} [AddCommMonoid B] (f : ℤ → B) :
    ∑ j ∈ Finset.Icc (0 : ℤ) n, f j = ∑ j ∈ Finset.range (n+1), f j := by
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
    rw [Int.toNat_of_nonneg hi.1]

theorem natSum_eq :
    sumAlong 0 (fun j => V j.toNat) n = natSum V n := by
  unfold sumAlong
  rw [natInterval]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Int.toNat_natCast,show ((n : ℤ)-i).toNat = n-i by omega]

theorem signedInterval (f : ℕ → ℤ) :
    ∑ j ∈ Finset.Icc (0 : ℤ) n, sign j * f j.toNat =
      ∑ j ∈ Finset.range (n+1), (-1 : ℤ)^j * f j := by
  rw [natInterval]
  simp only [sign_nat,Int.toNat_natCast]
end Oka.Grauert.Hyper.Numeric
