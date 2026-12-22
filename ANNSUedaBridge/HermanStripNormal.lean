module

public import ANNSUedaBridge.HermanStripCenter

/-! # ANNS III.3.11. Normality of the centered Cesàro averages. -/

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
open CircleKAM CircleDeg1Lift Complex
variable {θ r R s t x y : ℝ} {V L : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
  {z w : ℂ} {n m : ℕ}

theorem Traps.cesaro_bound (a : Traps V F r R) (n : ℕ) (hz : z ∈ strip (r/2)) :
    ‖cesaro F n z‖ ≤ 2*R + (1 + ‖z‖) := by
  rcases eq_or_ne n 0 with rfl|h
  · simp only [cesaro,Nat.cast_zero,div_zero,norm_zero]
    linarith [a.outer,norm_nonneg z]
  rw [cesaro,norm_div,norm_natCast,div_le_iff₀ (by positivity),mul_comm]
  refine (norm_sum_le _ _).trans ?_
  have b := Finset.sum_le_sum (s:=Finset.range n) fun k _ => a.center_bound k hz
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using b

theorem Traps.normal (a : Traps V F r R) :
    ∃ (G : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ AnalyticOnNhd ℂ G (strip (r/2)) ∧
      TendstoLocallyUniformlyOn (fun n => cesaro F (φ n)) G atTop (strip (r/2)) := by
  apply ANNS.ChapterIII.Uniformization.montel (strip_open _) a.cesaro_hol
  intro K sub co
  obtain ⟨M,o⟩ := co.isBounded.exists_norm_le
  refine ⟨2*R + (1+M),fun i z hz => (a.cesaro_bound i (sub hz)).trans ?_⟩
  gcongr
  exact o z hz

end Herman
end
end ANNS.ChapterIII.Dynamics
