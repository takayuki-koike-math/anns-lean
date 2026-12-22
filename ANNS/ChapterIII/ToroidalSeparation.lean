module

public import ANNS.ChapterIII.KazamaArithmetic
public import ANNS.ChapterIII.KazamaTheorem

/-! # ANNS III.2.202. The two real periods in [Koi12, §7.1], including strictness of the estimate -/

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

/-- The separation criterion for the period columns (1,p), (τ,q), (0,1). -/
def Separated (p q : ℝ) : Prop :=
  ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ i j : ℤ,
    ε * δ ^ n < max |n*p-i| |n*q-j|

theorem minimum (p q : ℝ) (n : ℕ) :
    IsLeast (Set.range (fun ij : ℤ × ℤ =>
      max |n*p-ij.1| |n*q-ij.2|)) (max (intDist (n*p)) (intDist (n*q))) := by
  rw [intDist_eq,intDist_eq]
  exact ⟨⟨(round (n*p),round (n*q)),rfl⟩,by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact max_le_max (round_le _ i) (round_le _ j)⟩

theorem separated_iff (p q : ℝ) : Separated p q ↔
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ n : ℕ, 0 < n →
      ε * δ ^ n < max (intDist (n*p)) (intDist (n*q)) := by
  constructor
  · rintro ⟨ε,δ,he,hd,h⟩
    exact ⟨ε,δ,he,hd,fun n hn => by rw [intDist_eq,intDist_eq]; exact h n hn _ _⟩
  rintro ⟨ε,δ,he,hd,h⟩
  exact ⟨ε,δ,he,hd,fun n hn i j => (h n hn).trans_le ((minimum p q n).2 ⟨(i,j),rfl⟩)⟩

theorem one_period : Separated 0 θ ↔ AsymptoticallyPositive θ := by
  rw [separated_iff]
  have hz : intDist 0 = 0 := by simp [intDist_eq]
  have hn (n : ℕ) : 0 ≤ intDist (n*θ) := by rw [intDist_eq]; exact abs_nonneg _
  simp only [mul_zero,hz,max_eq_right (hn _)]
  constructor
  · rintro ⟨ε,δ,he,hd,h⟩
    refine ⟨ε,1+|Real.log δ|,by assumption,by positivity,fun n h' => ?_⟩
    have hm : -(1+|Real.log δ|) ≤ Real.log δ := by linarith [neg_abs_le (Real.log δ)]
    have ht := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm
      (show (0:ℝ) ≤ n by positivity))
    rw [mul_comm (Real.log δ),Real.exp_natCast_mul,Real.exp_log hd] at ht
    exact (mul_le_mul_of_nonneg_left ht he.le).trans (h n h').le
  rintro ⟨C,b,hc,hb,h⟩
  refine ⟨C/2,Real.exp (-b),by positivity,by positivity,fun n h' => ?_⟩
  rw [← Real.exp_natCast_mul,mul_comm (n:ℝ)]
  exact (mul_lt_mul_of_pos_right (half_lt_self hc) (Real.exp_pos _)).trans_le (h n h')

theorem separation_233 : Separated 0 θ ↔ Bound (phase θ) :=
  one_period.trans (bound_phase_iff θ).symm

end ANNS.ChapterIII.Kazama.Toroidal
