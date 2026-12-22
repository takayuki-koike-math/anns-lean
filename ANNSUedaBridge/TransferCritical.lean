module

public import ANNSUedaBridge.TransferDilation

/-! # ANNS III.3.12. The neutral case by a limit of attracting maps. -/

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


/-- At a neutral fixed point damp the map and pass to the limit one
iterate at a time. No continuity of f outside the closed disk is needed. -/
theorem Disk.trapped (d : Disk f R) (hd : ‖deriv f 0‖ ≤ 1)
    (hc : c ∈ ball 0 R) (h' : deriv f c = 0) (n : ℕ) : f^[n] c ∈ ball 0 R := by
  have hm (m : ℕ) : ∀ᶠ t : ℝ in 𝓝[<] 1, (damp f t)^[m] c ∈ closedBall 0 R := by
    filter_upwards [d.damped] with t ht
    obtain ⟨ht0,ht1,hf⟩ := ht
    have hc' : deriv (damp f t) c = 0 := by rw [d.damp_deriv _ hc,h',mul_zero]
    refine ball_subset_closedBall (hf.trapped_attracting ?_ hc hc' m)
    rw [d.damp_deriv _ d.center,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
    exact (mul_le_of_le_one_right ht0.le hd).trans_lt ht1
  have hc₁ (m : ℕ) : Tendsto (fun t : ℝ => (damp f t)^[m] c) (𝓝[<] 1) (𝓝 (f^[m] c)) := by
    induction m with
    | zero => exact tendsto_const_nhds
    | succ m ih =>
      have hf := (d.analytic _ (isClosed_closedBall.mem_of_tendsto ih (hm m))).continuousAt
      have t := (Complex.continuous_ofReal.continuousWithinAt
        (s := Iio (1 : ℝ)) (x := 1)).tendsto.mul (hf.tendsto.comp ih)
      rw [Complex.ofReal_one,one_mul] at t
      simpa only [iterate_succ_apply',damp,Function.comp_def] using t
  have hmem (m : ℕ) := isClosed_closedBall.mem_of_tendsto (hc₁ m) (hm m)
  exact d.inverse_mem (hmem n) (by rw [← iterate_succ_apply' f n c]; exact hmem (n+1))

end Transfer
end
end ANNS.ChapterIII.Dynamics
