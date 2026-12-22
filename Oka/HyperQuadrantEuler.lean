module

public import Oka.HyperNaturalDiagonal

/-! Alternating sum of the abutment from a bounded first quadrant, without reference to the bounding rectangle in the conclusion. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 156000
variable {V : ℕ → ℕ → ℕ} {h : ℕ → ℕ} {u k : ℕ}

variable (b : ∀ j i, u < j ∨ k < i → V j i = 0)
include b

theorem natSum_zero {n : ℕ} (e : u+k < n) : natSum V n = 0 := by
  refine Finset.sum_eq_zero fun j _ => b _ _ (by omega)

theorem natSum_euler : alternating (u+k) (natSum V) =
    ∑ j ∈ Finset.range (u+1), (-1 : ℤ)^j * alternating k (V j) := by
  rw [← cast_euler]
  have e : euler 0 (u+k : ℕ) (fun i => natSum V i.toNat) =
      euler 0 (u+k : ℕ) (sumAlong 0 (fun j => V j.toNat)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨l,_⟩ := Finset.mem_Icc.mp hi
    obtain ⟨i,rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat,by omega⟩
    simp only [natSum_eq,Int.toNat_natCast]
  have v : ∀ j : ℤ, ∀ i, 0 ≤ j → (u : ℤ) < j ∨ k < i → V j.toNat i = 0 :=
    fun _ _ _ r => b _ _ (by omega)
  rw [e,Nat.cast_add,diagonal_euler 0 u k (fun j => V j.toNat) v]
  exact signedInterval u (fun j => alternating k (V j))

theorem NaturalMorse.total (g : NaturalMorse (natSum V) h) :
    Curve.alternating h = ∑ j ∈ Finset.range (u+1), (-1 : ℤ)^j * Curve.alternating (V j) := by
  have e : ∀ i ≥ u+k+1, h i = 0 := by
    intro i s
    exact Nat.eq_zero_of_le_zero ((g.weak i).trans (natSum_zero b s).le)
  have z : Curve.alternating h = alternating (u+k) h := Curve.alternating_eq e
  rw [z,← g.euler (u+k) (natSum_zero b (by omega)),natSum_euler b]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (Curve.alternating_eq
    (d := V j) (m := k+1) (fun i r => b j i (.inr r))).symm

theorem NaturalMorse.total_finsum (g : NaturalMorse (natSum V) h) :
    Curve.alternating h = ∑ᶠ j, (-1 : ℤ)^j * Curve.alternating (V j) := by
  rw [g.total b]
  symm
  apply finsum_eq_sum_of_support_subset
  intro i e
  apply Finset.mem_range.mpr
  by_contra! r
  have z : Curve.alternating (V i) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun j => by simp only [b i j (.inl r),Nat.cast_zero,mul_zero]
  exact e (show (-1 : ℤ)^i * Curve.alternating (V i) = 0 by rw [z,mul_zero])
end Oka.Grauert.Hyper.Numeric
