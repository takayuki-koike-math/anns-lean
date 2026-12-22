module

public import ANNS.ChapterIII.FiniteLelongNumber

/-! # ANNS III.2.102. The supremum in (174) is a maximum and the admissible slopes form a closed interval -/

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

theorem Window.sharp (hw : Window D u x r M) (ho : IsOpen D) (hu : Psh D u)
    (hy : y ∈ ball x r) (he : y ≠ x) :
    u y ≤ (↑(M - number u x * (Real.log (r ^ 2) - logSqDist x y)) : WithBot ℝ) := by
  by_cases hf : u y = ⊥
  · rw [hf]
    exact bot_le
  have hz : 0 ∈ rates u x :=
    ⟨le_rfl,zero_rate hu.upper (mem_of_superset (closedBall_mem_nhds _ hw.radius) hw.inside)⟩
  have hd := sub_pos.mpr (log_lt he (mem_ball_iff_norm.mp hy))
  have h : number u x ≤ (M - (u y).unbot hf) / (Real.log (r ^ 2) - logSqDist x y) :=
    csSup_le ⟨0,hz⟩ (fun _ hc ↦ hw.ceiling ho hu hy he hf hc.2)
  rw [le_div_iff₀ hd] at h
  conv_lhs => rw [← WithBot.coe_unbot (u y) hf]
  exact WithBot.coe_le_coe.mpr (by linarith)

theorem Valid.attained (h : Valid u x) : Rate u x (number u x) := by
  obtain ⟨D,ho,hx,hu,_⟩ := h
  obtain ⟨r,M,hw⟩ := window hu (ho.mem_nhds hx)
  refine ⟨M - number u x * Real.log (r ^ 2),?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hw.radius),
    self_mem_nhdsWithin] with y hy he
  refine (hw.sharp ho hu hy he).trans_eq (congrArg (fun z : ℝ ↦ (z : WithBot ℝ)) ?_)
  ring

variable [Nontrivial E]

theorem Valid.greatest (h : Valid u x) : IsGreatest (rates u x) (number u x) :=
  ⟨⟨h.nonneg,h.attained⟩,fun _ hc ↦ hc.2.le hc.1 h⟩

theorem Valid.iff (h : Valid u x) : Rate u x c ↔ c ≤ number u x := by
  refine ⟨fun hc ↦ ?_,h.attained.mono⟩
  rcases le_total 0 c with hp|hp
  · exact hc.le hp h
  exact hp.trans h.nonneg

theorem Valid.interval (h : Valid u x) : rates u x = Icc 0 (number u x) :=
  Set.ext fun _ ↦ and_congr_right fun _ ↦ h.iff

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
