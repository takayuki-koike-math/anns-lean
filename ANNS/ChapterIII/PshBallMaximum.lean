module

public import ANNS.ChapterIII.PshBallFinite
public import ANNS.ChapterIII.PshAlgebra
public import ANNS.ChapterIII.PshAtlas

/-! # ANNS III.2.90. Equality in the ball submean inequality forces constancy, including dimension zero and value minus infinity. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent

variable {n m : ℕ} {U : Set (H n)} {f g : H n → WithBot ℝ} {x : H n} {r : ℝ}

theorem Psh.maximum_ball (hf : Psh U f) (hs : closedBall x r ⊆ U)
    (hm : ∀ y ∈ ball x r, f y ≤ f x) : EqOn f (fun _ ↦ f x) (ball x r) := by
  by_cases hx : f x = ⊥
  · exact fun y hy ↦ le_antisymm (hm y hy) (hx.symm ▸ bot_le)
  obtain ⟨hn,hi,hb⟩ := hf.finite_ball volume hs hx
  have he (z : H n) (hz : f z ≠ ⊥) : (realValue f z : WithBot ℝ) = f z := by
    obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hz
    simp [realValue,← ha]
  have hle : realValue f ≤ᵐ[volume.restrict (ball x r)] (fun _ ↦ realValue f x) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,hn] with z hz hne
    exact WithBot.coe_le_coe.mp ((he z hne).trans_le ((hm z hz).trans_eq (he x hx).symm))
  have hc : IntegrableOn (fun _ ↦ realValue f x) (ball x r) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hie := integral_mono_ae hi hc hle
  have hge : (∫ _ in ball x r, realValue f x) ≤ ∫ z in ball x r, realValue f z := by
    rwa [setIntegral_const,smul_eq_mul]
  have eq := (integral_eq_iff_of_ae_le hi hc hle).mp (le_antisymm hie hge)
  refine unique_ae (μ := volume) isOpen_ball (hf.mono (ball_subset_closedBall.trans hs))
    (constant _ _) ?_
  filter_upwards [hn,eq] with y hy heq
  exact (he y hy).symm.trans ((congrArg (fun b : ℝ ↦ (b : WithBot ℝ)) heq).trans (he x hx))

theorem Psh.local_maximum (hf : Psh U f) (hu : U ∈ 𝓝 x) (hm : IsLocalMax f x) :
    ∀ᶠ z in 𝓝 x,f z = f x := by
  obtain ⟨r,hr,hs⟩ := small_balls (inter_mem hu (show {y | f y ≤ f x} ∈ 𝓝 x from hm))
  have h := hf.maximum_ball (x := x) (r := r) (hs.trans inter_subset_left)
    (fun _ hy ↦ (hs (ball_subset_closedBall hy)).2)
  exact (eventually_mem_set.mpr (ball_mem_nhds x hr)).mono fun _ hz ↦ h hz

end ANNS.ChapterIII.Plurisubharmonic
