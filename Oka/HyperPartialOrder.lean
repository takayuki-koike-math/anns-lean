module

public import Oka.HyperMorse

/-! The adjacent-pair relation is exactly the family of strong Morse inequalities for all truncated alternating sums. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 87000
variable {r n : ℤ} {v h w : ℤ → ℕ}

theorem partial_congr (e : ∀ i ∈ Set.Icc r n, v i = h i) :
    partialEuler r n v = partialEuler r n h := by
  unfold partialEuler euler
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i b => ?_)
  rw [e i (Finset.mem_Icc.mp b)]

theorem partial_before (v : ℤ → ℕ) (e : n < r) : partialEuler r n v = 0 := by
  simp [partialEuler,euler,Finset.Icc_eq_empty_of_lt e]

theorem partial_next (v : ℤ → ℕ) (e : r ≤ n+1) :
    partialEuler r n v + partialEuler r (n+1) v = v (n+1) := by
  unfold partialEuler
  rw [euler_step r n v e,mul_add,← mul_assoc,sign_square,sign_step]
  ring

theorem partial_sum (v : ℤ → ℕ) (e : r ≤ n) :
    partialEuler r (n-1) v + partialEuler r n v = v n := by
  simpa only [sub_add_cancel] using partial_next (n := n-1) (r := r) v (by omega)

theorem morse_iff : Morse r v h ↔ ∀ n, partialEuler r n h ≤ partialEuler r n v := by
  refine ⟨fun t => t.strong,fun l => ?_⟩
  let d := fun n => (partialEuler r n v - partialEuler r n h).toNat
  have a (n : ℤ) : (d n : ℤ) = partialEuler r n v - partialEuler r n h :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (l n))
  refine ⟨d,fun n b => ?_,fun i e => ?_⟩
  · simp [d,partial_before _ b]
  have p := partial_sum v e
  have q := partial_sum h e
  have s := a i
  have t := a (i-1)
  omega

theorem Morse.trans (a : Morse r v h) (b : Morse r h w) : Morse r v w :=
  morse_iff.mpr fun n => (b.strong n).trans (a.strong n)
end Oka.Grauert.Hyper.Numeric
