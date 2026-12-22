module

public import ANNSUedaBridge.HermanFiniteBudget

/-! # ANNS III.3.11. The target width is reached after a number of steps depending only on the angle. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Brjuno Renormalization CircleKAM
variable {θ C L x y r s t u v A B D : ℝ} {n m i j k : ℕ} {w : ℕ → ℝ}
  {V W : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
variable {d : ℝ → ℝ → ℝ}

theorem Allowance.target (a : Allowance C A D) (h : Irrational θ) (v : 664000 ≤ A)
    (l : phi (alpha θ (m+k)) ≤ height (alpha θ m) k) :
    664000 * (1+phi (alpha θ (m+k))) ≤ quota θ A D m k := by
  have c := phi_nonneg (irrational h (m+k))
  have r := mul_le_mul v l c (zero_le_one.trans a.positive.2.1)
  unfold quota
  linarith only [r,excess_ge h a.positive.2.2.le (m+k),a.err,a.const,v]

theorem Allowance.diverges (a : Allowance C A D) (h : Irrational θ)
    (l : 4*D ≤ w m) (b : B ≤ 2*D)
    (g : ∀ n ≥ m, B ≤ w n → Growth C (cost θ n) (w n) (w (n+1))) :
    Tendsto w atTop atTop := by
  have q (k : ℕ) : quota θ A D m k ≤ w (m+k) := by
    induction k with
    | zero => exact (a.start _ _).trans l
    | succ k ih =>
      rw [← Nat.add_assoc]
      exact a.pass h ih (g _ (Nat.le_add_right _ _) (by linarith [a.reserve h m k]))
  refine (tendsto_add_atTop_iff_nat m).mp ?_
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro k
  rw [Nat.add_comm]
  linarith only [a.positive.2.2,a.reserve h m k,q k]

end Herman
end
end ANNS.ChapterIII.Dynamics
