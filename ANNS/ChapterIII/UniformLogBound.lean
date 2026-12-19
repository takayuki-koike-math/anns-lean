module

public import ANNS.ChapterIII.RateAlongLine

/-! # ANNS III.2.102. A single closed ball and additive constant work for every admissible rate -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.LelongNumber

open Set Filter Topology Metric TopologicalSpace MeasureTheory ANNS.OneVariable
open scoped Classical Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {x y : E} {u v : E → WithBot ℝ} {D : Set E} {c b M R r : ℝ}

variable [NormedSpace ℂ E]

structure Window (D : Set E) (u : E → WithBot ℝ) (x : E) (r M : ℝ) : Prop where
  radius : 0 < r
  inside : closedBall x r ⊆ D
  bounded : ∀ y ∈ closedBall x r,u y ≤ (M : WithBot ℝ)

theorem window (hu : Psh D u) (hx : D ∈ 𝓝 x) : ∃ r M : ℝ,Window D u x r M := by
  obtain ⟨M,hM⟩ : ∃ M : ℝ,u x < (M : WithBot ℝ) := by
    cases u x with
    | bot => exact ⟨0,WithBot.bot_lt_coe _⟩
    | coe y => exact ⟨y+1,WithBot.coe_lt_coe.mpr (by linarith)⟩
  have h := hu.upper x (mem_of_mem_nhds hx) _ hM
  rw [nhdsWithin_eq_nhds.mpr hx] at h
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hx h)
  exact ⟨r,M,hr,fun _ hy ↦ (hs hy).1,fun _ hy ↦ (hs hy).2.le⟩

theorem Window.bound (hw : Window D u x r M) (ho : IsOpen D) (hu : Psh D u)
    (hc : Rate u x c) (hy : y ∈ closedBall x r) (he : y ≠ x) :
    u y ≤ (↑(M - c * (Real.log (r ^ 2) - logSqDist x y)) : WithBot ℝ) := by
  have hv : 0 < ‖y-x‖ := norm_sub_pos_iff.mpr he
  have hv' := sub_ne_zero.mpr he
  have hR : 1 ≤ r / ‖y-x‖ := (one_le_div hv).mpr (mem_closedBall_iff_norm.mp hy)
  have hs : closedBall (0:ℂ) (r / ‖y-x‖) ⊆ line x (y-x) ⁻¹' D := by
    intro z hz
    apply hw.inside
    rw [mem_closedBall_iff_norm,line_distance]
    exact (le_div_iff₀ hv).mp (by simpa using mem_closedBall_iff_norm.mp hz)
  have hm (z : ℂ) (hz : z ∈ sphere (0:ℂ) (r / ‖y-x‖)) :
      (u ∘ line x (y-x)) z ≤ (M : WithBot ℝ) := by
    apply hw.bounded
    rw [mem_closedBall_iff_norm,line_distance]
    exact (le_div_iff₀ hv).mp (by simpa using (mem_sphere_iff_norm.mp hz).le)
  have h := disk_bound (ho.preimage (line_cont x (y-x))) (hu.slice x (y-x) hv')
    (hc.line hv') hR hs hm
  rw [div_pow,Real.log_div (pow_ne_zero _ hw.radius.ne') (pow_ne_zero _ hv.ne'),
    Function.comp_apply,line,one_smul,add_sub_cancel] at h
  exact h

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
