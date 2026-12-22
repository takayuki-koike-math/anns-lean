module

public import ANNS.ChapterIII.LelongLevelClosed

/-! # ANNS III.2.113. Comparing a local weight with a logarithmic barrier on annuli. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open TopologicalSpace
open scoped Classical
namespace ANNS.ChapterIII.MetricRegularization

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open Set Function Filter Topology
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic LelongNumber
open Real InnerProductSpace MeasureTheory Metric

variable {b c r R M : ℝ}

/-- Maximum on a compact set. The strict perturbation works also at a multiply
connected boundary, without any boundary regularity. -/
theorem compact_compare {U K : Set ℂ} {f : ℂ → WithBot ℝ} {z : ℂ}
    (ho : IsOpen U) (hf : SubharmonicOn f U) (hk : IsCompact K) (hs : K ⊆ U)
    (hb : K ⊆ closedBall 0 R)
    (h : ∀ x ∈ K, K ∉ 𝓝 x → f x ≤ (b : WithBot ℝ)) (hz : z ∈ K) :
    f z ≤ (b : WithBot ℝ) := by
  let g := clip b f
  apply (clip_le_iff.mp (show g z ≤ b from ?_)).2
  suffices ∀ ε : ℝ, 0 < ε → g z + ε * ‖z‖^2 ≤ b + ε * R^2 by
    have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using le_of_tendsto_of_tendsto
      ((tendsto_const_nhds (x := g z)).add (h0.mul_const (‖z‖^2)))
      ((tendsto_const_nhds (x := b)).add (h0.mul_const (R^2)))
      (eventually_mem_nhdsWithin.mono this)
  intro ε hε
  let p := fun x : ℂ => ε * ‖x‖ ^ 2
  have hp : Continuous p := by unfold p; fun_prop
  have hg : UpperSemicontinuousOn g K := (upper_clip hf.upper _).mono hs
  obtain ⟨x,hx,hm⟩ := (hg.add hp.continuousOn.upperSemicontinuousOn).exists_isMaxOn ⟨z,hz⟩ hk
  by_cases hi : K ∈ 𝓝 x
  · obtain ⟨ρ,⟨hρ,hρK⟩,havg⟩ :=
      ((small_discs hi).and (hf.clip_mean (ho.mem_nhds (hs hx)) b)).exists
    have hgi : CircleIntegrable g x ρ := clip_integrable hf.upper hρ.le
      (sphere_subset_closedBall.trans (hρK.trans hs)) b
    have hpi : CircleIntegrable p x ρ := hp.continuousOn.circleIntegrable'
    have ha := circleAverage_mono (hgi.add hpi) (circleIntegrable_const ((g+p) x) x ρ)
      (fun y hy => hm (hρK (sphere_subset_closedBall
        (show y ∈ sphere x ρ by rwa [abs_of_pos hρ] at hy))))
    have hpe : circleAverage p x ρ = ε * (‖x‖^2 + ρ^2) := by
      change circleAverage (ε • fun y : ℂ => ‖y‖^2) x ρ = _
      rw [circleAverage_smul,circle_norm]; rfl
    rw [circleAverage_add hgi hpi,circleAverage_const,hpe,Pi.add_apply] at ha
    change g x ≤ circleAverage g x ρ at havg
    change _ ≤ g x + ε * ‖x‖ ^ 2 at ha
    exfalso
    linarith [mul_pos hε (sq_pos_of_pos hρ)]
  have hn : ‖x‖ ≤ R := by simpa using mem_closedBall_iff_norm.mp (hb hx)
  exact (show (g+p) z ≤ (g+p) x from hm hz).trans
    (add_le_add (clip_le_iff.mpr ⟨le_rfl,h x hx hi⟩)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hε.le))

theorem disk_annulus {f : ℂ → WithBot ℝ} {U : Set ℂ} (ho : IsOpen U)
    (hf : SubharmonicOn f U) (hr : 0 < r) (h₁ : r ≤ 1) (h₂ : 1 ≤ R)
    (hs : closedBall 0 R ⊆ U)
    (hi : ∀ z ∈ sphere (0:ℂ) r, f z ≤ (↑(c * Real.log (r^2) + b) : WithBot ℝ))
    (he : ∀ z ∈ sphere (0:ℂ) R, f z ≤ (↑(c * Real.log (R^2) + b) : WithBot ℝ)) :
    f 1 ≤ (b : WithBot ℝ) := by
  let K := closedBall (0:ℂ) R \ ball 0 r
  have hk : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  let V := U ∩ {0}ᶜ
  have hv : IsOpen V := ho.inter isClosed_singleton.isOpen_compl
  have hu : K ⊆ V := by
    intro z hz
    refine ⟨hs hz.1,?_⟩
    exact fun e => hz.2 ((show z = 0 from e).symm ▸ mem_ball_self hr)
  have hp : SubharmonicOn (f + offset c) V :=
    Slice.sum hv (hf.mono inter_subset_left) ((offset_subharmonic c).mono inter_subset_right)
  have hx : (1 : ℂ) ∈ K := ⟨by simpa using h₂, by simpa using h₁⟩
  have h : (f + offset c) 1 ≤ (b : WithBot ℝ) := by
    refine compact_compare hv hp hk hu (show K ⊆ closedBall 0 R from sdiff_subset) ?_ hx
    intro z hz hn
    apply (offset_bound (show z ≠ 0 from (hu hz).2)).mpr
    rcases (mem_closedBall.mp hz.1).eq_or_lt with ho'|hl
    · rw [show ‖z‖ = R by simpa using ho']
      exact he _ ho'
    rcases (not_lt.mp (mt mem_ball.mpr hz.2)).eq_or_lt with hi'|hg
    · rw [show ‖z‖ = r by simpa using hi'.symm]
      exact hi _ hi'.symm
    exfalso
    apply hn
    change ∀ᶠ y in 𝓝 z, y ∈ K
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hl),
      (continuousAt_id.dist continuousAt_const).eventually (lt_mem_nhds hg)] with y hy hy'
    exact ⟨ball_subset_closedBall hy, not_lt.mpr (le_of_lt hy')⟩
  simpa only [norm_one,one_pow,Real.log_one,mul_zero,zero_add] using
    (offset_bound (f := f) (b := c) one_ne_zero).mp h

end ANNS.ChapterIII.MetricRegularization


