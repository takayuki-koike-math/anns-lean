module

public import ANNSUedaBridge.HermanFiniteStep

/-! # ANNS III.3.11. A universal starting width and a finite arithmetic stopping index. -/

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

theorem budget (p : 1 ≤ C) (B : ℝ) :
    ∃ A D, 664000 ≤ A ∧ B ≤ 2*D ∧ Allowance C A D := by
  let A := max (2*C) (max 664000 B)
  obtain ⟨D,d⟩ := allowance p (show 2*C ≤ A from le_max_left _ _)
  have q : max 664000 B ≤ A := le_max_right _ _
  exact ⟨A,D,(le_max_left _ _).trans q,by
    linarith [(le_max_right 664000 B).trans q,d.err,d.positive.2.1],d⟩

def quota (θ A D : ℝ) (m k : ℕ) :=
  A * height (alpha θ m) k + excess θ D (m+k)

theorem Allowance.start (a : Allowance C A D) (θ : ℝ) (m : ℕ) :
    quota θ A D m 0 ≤ 4*D := by
  rw [quota,height,mul_zero,zero_add]
  exact excess_le a.positive.2.2.le _ _

theorem Allowance.reserve (a : Allowance C A D) (h : Irrational θ) (m k : ℕ) :
    2*D + k ≤ quota θ A D m k := by
  have b := height_ge (irrational h m) k
  rw [quota,add_comm (2*D)]
  exact add_le_add (b.trans (le_mul_of_one_le_left ((Nat.cast_nonneg k).trans b) a.positive.2.1))
    (excess_ge h a.positive.2.2.le _)

theorem Allowance.pass (a : Allowance C A D) (h : Irrational θ)
    (l : quota θ A D m k ≤ r) (g : Growth C (cost θ (m+k)) r s) :
    quota θ A D m (k+1) ≤ s := by
  rw [quota,step h,← Nat.add_assoc]
  exact g.step a h ((Nat.cast_nonneg _).trans (height_ge (irrational h m) k)) l

end Herman
end
end ANNS.ChapterIII.Dynamics
