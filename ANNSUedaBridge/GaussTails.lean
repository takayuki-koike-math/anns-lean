module

public import ANNSUedaBridge.CollarGauss
public import ANNSUedaBridge.BrjunoLogarithm

/-! # ANNS III.3.12. Fractional parts and the continued fraction stream. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
open GenContFract Brjuno ANNS.ChapterIII.SmallCycles
variable {θ x A r s C : ℝ} {n m i j N : ℕ}


def tail (θ : ℝ) : ℕ → ℝ
  | 0 => θ
  | n+1 => (Int.fract (tail θ n))⁻¹

def alpha (θ : ℝ) (n : ℕ) := Int.fract (tail θ n)

theorem alpha_zero (θ : ℝ) : alpha θ 0 = Int.fract θ := rfl

theorem alpha_succ (θ : ℝ) (n : ℕ) :
    alpha θ (n+1) = Int.fract (alpha θ n)⁻¹ := rfl

theorem tail_irr (h : Irrational θ) (n : ℕ) : Irrational (tail θ n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [tail]
    exact (ih.sub_intCast ⌊tail θ n⌋).inv

theorem alpha_pos (h : Irrational θ) (n : ℕ) : 0 < alpha θ n :=
  (Int.fract_nonneg _).lt_of_ne' ((tail_irr h n).sub_intCast ⌊tail θ n⌋).ne_zero

theorem alpha_lt (θ : ℝ) (n : ℕ) : alpha θ n < 1 := Int.fract_lt_one _

theorem tail_stream (h : Irrational θ) (n : ℕ) :
    IntFractPair.stream θ n = some (IntFractPair.of (tail θ n)) := by
  induction n with
  | zero => rfl
  | succ n ih => exact IntFractPair.stream_succ_of_some ih (alpha_pos h n).ne'

theorem part_den (h : Irrational θ) (n : ℕ) :
    (GenContFract.of θ).s.get? n = some ⟨1,(⌊(alpha θ n)⁻¹⌋:ℝ)⟩ :=
  get?_of_eq_some_of_succ_get?_intFractPair_stream (tail_stream h (n+1))

end Renormalization
end
end ANNS.ChapterIII.Dynamics
