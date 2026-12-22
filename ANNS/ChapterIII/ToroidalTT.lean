module

public import ANNS.ChapterIII.ToroidalSeparation

/-! # ANNS III.2.202. The signed lattice estimate (TT) and the fixed prefactor in [Koi12] -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

variable {p q θ : ℝ}

/-- Estimate in toroidal coordinates, with the sup norm and reciprocal base. -/
def TT (p q : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ n : ℤ,n ≠ 0 → ∀ i j : ℤ,
    d ^ n.natAbs ≤ max |n*p-i| |n*q-j|

theorem tt_iff : TT p q ↔ Separated p q := by
  constructor
  · rintro ⟨d,hd,h⟩
    refine ⟨1/2,d,by norm_num,hd,fun n hn i j => ?_⟩
    have e := h n (by exact_mod_cast hn.ne') i j
    rw [Int.natAbs_natCast,Int.cast_natCast] at e
    exact (mul_lt_of_lt_one_left (by positivity) (by norm_num : (1:ℝ)/2 < 1)).trans_le e
  rintro ⟨ε,δ,he,hd,h⟩
  let r := min ε 1
  have hr : 0 < r := lt_min he one_pos
  have pos (n : ℕ) (hn : 0 < n) (i j : ℤ) :
      (r*δ)^n ≤ max |n*p-i| |n*q-j| := by
    rw [mul_pow]
    have hv : r^n ≤ r := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [pow_succ]
      exact mul_le_of_le_one_left hr.le (pow_le_one₀ hr.le (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_right (hv.trans (min_le_left _ _)) (by positivity)).trans
      (h n hn i j).le
  refine ⟨r*δ,by positivity,fun n hn i j => ?_⟩
  cases n with
  | ofNat m =>
    rw [show Int.ofNat m = (m:ℤ) from rfl,Int.natAbs_natCast,Int.cast_natCast]
    exact pos m (Nat.pos_of_ne_zero (fun e => hn (by subst m; rfl))) i j
  | negSucc m =>
    have h₀ := pos (m+1) (by omega) (-i) (-j)
    have eq : Int.negSucc m = -((m+1:ℕ):ℤ) := rfl
    rw [eq,Int.natAbs_neg,Int.natAbs_natCast,Int.cast_neg,Int.cast_natCast]
    have hs (x : ℝ) (k : ℤ) :
        |-(↑(m+1:ℕ) : ℝ)*x-k| = |↑(m+1:ℕ)*x-↑(-k)| := by
      rw [Int.cast_neg]
      calc
        _ = |-(↑(m+1:ℕ)*x- -↑k)| := congrArg abs (by ring)
        _ = _ := abs_neg _
    rw [hs,hs]
    exact h₀

theorem tt_233 : TT 0 θ ↔ Bound (phase θ) := tt_iff.trans separation_233

end ANNS.ChapterIII.Kazama.Toroidal
