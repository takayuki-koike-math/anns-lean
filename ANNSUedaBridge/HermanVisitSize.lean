module

public import ANNSUedaBridge.HermanVisitCharacterization
public import ANNSUedaBridge.HermanGrowthMargin

/-! # ANNS III.3.11. A family of target half-widths for the inverse construction. -/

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
open Brjuno Renormalization
variable {θ x y z D C A B R r s t u v w L : ℝ} {m n k i j N : ℕ}
/-- The input band has half-width s. The quotient needs half-width r.
A is the reciprocal of the rotation number at the new level. -/
structure Room (D A r s : ℝ) : Prop where
  large : 1 ≤ D
  period : 1 < A
  output : D ≤ r
  input : D ≤ s
  margin : r + D ≤ s/A + Real.log (min A s) / 1000

def radius (θ x D : ℝ) (n : ℕ) := scan θ x n / 1000 - excess θ (2*D) n

theorem radius_lower (h : Irrational θ) (p : 1 ≤ D) (s : 16000*D ≤ x) (n : ℕ) :
    scan θ x n / 2000 ≤ radius θ x D n := by
  rw [radius]
  linarith [excess_le (show 0 ≤ 2*D by linarith) θ n,scan_start h x n]

theorem radius_large (h : Irrational θ) (p : 1 ≤ D) (s : 16000*D ≤ x) (n : ℕ) :
    D ≤ radius θ x D n :=
  le_trans (by linarith [scan_start h x n]) (radius_lower h p s n)

theorem radius_div (h : Irrational θ) (n : ℕ) :
    radius θ x D (n+1) / (alpha θ n)⁻¹ =
      alpha θ n * scan θ x (n+1) / 1000 -
      Real.exp (-cost θ n) * excess θ (2*D) (n+1) := by
  rw [radius,cost,Real.exp_neg,Real.exp_log (inv_pos.mpr (alpha_pos h n)),inv_inv,div_inv_eq_mul]
  ring
end Herman
end
end ANNS.ChapterIII.Dynamics
