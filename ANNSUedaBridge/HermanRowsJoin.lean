module

public import ANNSUedaBridge.HermanRowsDisk

/-! # ANNS III.3.11. Symmetry, size, and the transition on the real interval. -/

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
open Renormalization Complex
open scoped ComplexConjugate
variable {A H M N r u v y x : ℝ} {z w a b c d : ℂ}
  {F G J U : ℂ → ℂ} {f g h : ℝ → ℂ}
theorem DiskJet.join_mirror (d : DiskJet H M F) (s : 0 ≤ H)
    (u : ∀ x : ℝ, conj (F x) = F x) (z : ℂ) :
    joinPeriod H F (conj z) = conj (joinPeriod H F z) := by
  have m (w : ℂ) : clipped H F (conj w) = conj (clipped H F w) := by
    rw [clipped,clipped,norm_conj]
    split
    · exact d.mirror s u ‹_›
    rw [map_zero]
  simp only [joinPeriod,blend,conj_re,ofReal_one,map_add,map_mul,conj_ofReal,
    ← m,map_sub,map_one]

theorem DiskJet.join_near (d : DiskJet H M F) (z : ℂ) : ‖joinPeriod H F z-z‖ ≤ M := by
  rw [joinPeriod,blend,add_sub_cancel_left,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (d.clipped_le _)
  rw [rise,norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem join_seam (s : 1 ≤ H) (F : ℂ → ℂ) (l : |x| < 1/12) :
    joinPeriod H F x = (x:ℂ) ∧ joinPeriod H F (x+1) = F x + (x+1) := by
  constructor
  · rw [joinPeriod,blend,ofReal_re,rise_left (by linarith [abs_lt.mp l]),ofReal_zero,zero_mul,
      add_zero]
  rw [joinPeriod,blend,add_re,ofReal_re,one_re,rise_right (by linarith [abs_lt.mp l]),
    ofReal_one,one_mul,add_sub_cancel_right,clipped,ite_eq_left (by
      rw [norm_real,Real.norm_eq_abs]; linarith),add_comm]
end Herman
end
end ANNS.ChapterIII.Dynamics
