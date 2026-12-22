module

public import ANNSUedaBridge.TransferInverse

/-! # ANNS III.3.12. The critical orbit of an attracting disk. -/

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
namespace Transfer
variable {r R δ s : ℝ} {a b c z w : ℂ} {f g : ℂ → ℂ} {n m : ℕ}


theorem Disk.trapped_attracting (d : Disk f R) (hd : ‖deriv f 0‖ < 1)
    (hc : c ∈ ball 0 R) (h' : deriv f c = 0) (n : ℕ) : f^[n] c ∈ ball 0 R := by
  by_contra he
  obtain ⟨δ,hδ,hδR,ha⟩ := d.avoids hc h' he
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hd).mul_const (R/δ)
  rw [zero_mul] at ht
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨g,hg,hg0,hgi,hgd⟩ := d.inverse_iterates ha hδ hδR m
  have hm' : MapsTo g (ball 0 δ) (closedBall (g 0) R) := by
    rw [hg0]
    exact fun x hx => ball_subset_closedBall (hgi x hx).1
  have hle := Complex.norm_deriv_le_div_of_mapsTo_ball hg.differentiableOn hm' hδ
  have hprod := congrArg norm hgd
  rw [norm_mul,norm_pow,norm_one] at hprod
  exact (hprod.symm.trans_le (mul_le_mul_of_nonneg_left hle (by positivity))).not_gt hm

end Transfer
end
end ANNS.ChapterIII.Dynamics
