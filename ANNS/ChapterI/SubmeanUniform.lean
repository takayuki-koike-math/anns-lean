module

public import ANNS.ChapterI.SubmeanL1

/-! # Appendix pp.858–861 · Poisson integrability and the uniform upper bound
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}

/-- With a finite value at the evaluation point we also obtain genuine
integrability on the boundary with the indicated weight. -/
theorem poisson_integral (hu : SubharmonicOn u U) (hs : closedBall (0 : ℂ) R ⊆ U)
    (hw : w ∈ ball (0 : ℂ) R) (hf : u w ≠ ⊥) :
    (∀ᵐ θ ∂volume.restrict (Ioc 0 (2*π)),u (circleMap 0 R θ) ≠ ⊥) ∧
      CircleIntegrable (poissonKernel 0 w • realPart u) 0 R ∧
      realPart u w ≤ circleAverage (poissonKernel 0 w • realPart u) 0 R := by
  have hR := pos_of_mem_ball hw
  let T := circleMap 0 R
  let p := fun θ ↦ poissonKernel 0 w (T θ)
  have hp (θ : ℝ) : 0 < p θ := kernel_pos hw (circleMap_mem_sphere _ hR.le θ)
  have hi (n : ℕ) : IntegrableOn (fun θ ↦ p θ * clip (-(n:ℝ)) u (T θ)) (Ioc 0 (2*π)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mp
      ((clip_integrable hu.upper hR.le (sphere_subset_closedBall.trans hs) (-(n:ℝ))).continuousOn_smul
        (kernel_cont hw))
  have ha (n : ℕ) : 2*π * realPart u w ≤
      ∫ θ in Ioc 0 (2*π),p θ * clip (-(n:ℝ)) u (T θ) := by
    have hg := hu.poisson_clip hs hw (-(n:ℝ))
    rw [circleAverage_def,intervalIntegral.integral_of_le two_pi_pos.le,smul_eq_mul,
      le_inv_mul_iff₀ two_pi_pos] at hg
    apply le_trans _ hg
    apply mul_le_mul_of_nonneg_left _ two_pi_pos.le
    obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hf
    simp [realPart,clip,← ha]
  obtain ⟨hne,hint,hle⟩ := remove_floor (μ := volume.restrict (Ioc 0 (2*π)))
    (T := T) (p := p) (u := u) (Eventually.of_forall hp) hi _ ha
  refine ⟨hne,(intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mpr hint,?_⟩
  rw [circleAverage_def,intervalIntegral.integral_of_le two_pi_pos.le,smul_eq_mul,
    le_inv_mul_iff₀ two_pi_pos]
  exact hle

def excess (A : ℝ) (u : ℂ → WithBot ℝ) (z : ℂ) := clip A u z - A

theorem excess_nonneg (A : ℝ) (u : ℂ → WithBot ℝ) (z : ℂ) : 0 ≤ excess A u z :=
  sub_nonneg.mpr (floor_le _ _ _)

theorem excess_integrable (hu : SubharmonicOn u U) (hs : closedBall c R ⊆ U) (A : ℝ) :
    IntegrableOn (excess A u) (ball c R) :=
  (clipped_integrable (hu.upper.mono hs) A).sub (integrableOn_const measure_ball_lt_top.ne)

theorem excess_bound (hu : SubharmonicOn u U) (hs : closedBall (0 : ℂ) R ⊆ U)
    {δ : ℝ} (hd : 0 < δ) (hz : closedBall z δ ⊆ ball (0 : ℂ) R) (A : ℝ) :
    π * δ^2 * excess A u z ≤ ∫ y in ball (0 : ℂ) R,excess A u y := by
  refine le_trans ?_ (setIntegral_mono_set (excess_integrable hu hs A)
    (Eventually.of_forall (excess_nonneg _ _)) (Eventually.of_forall
      (ball_subset_closedBall.trans hz)))
  have he := hz.trans (ball_subset_closedBall.trans hs)
  unfold excess
  rw [integral_sub (clipped_integrable (hu.upper.mono he) A)
    (integrableOn_const measure_ball_lt_top.ne),setIntegral_const,area z hd.le,smul_eq_mul,mul_sub]
  exact sub_le_sub (by simpa [area z hd.le] using hu.area_clip he A) le_rfl

variable {vseq : ℕ → ℂ → WithBot ℝ} {A B α ρ : ℝ}

theorem excess_limit (hu : ∀ k,SubharmonicOn (vseq k) (ball 0 r))
    (hr : R < r) (hb : ∀ k,∀ z ∈ ball (0 : ℂ) R,vseq k z ≤ B)
    (hl : ∀ z ∈ ball (0 : ℂ) R,limsup (fun k ↦ vseq k z) atTop ≤ A) (ha : A < α) :
    Tendsto (fun k ↦ ∫ z in ball (0 : ℂ) R,excess α (vseq k) z) atTop (𝓝 0) := by
  have hc : closedBall (0 : ℂ) R ⊆ ball 0 r := closedBall_subset_ball hr
  simpa only [integral_zero] using
    (tendsto_integral_of_dominated_convergence (μ := volume.restrict (ball (0 : ℂ) R))
    (F := fun k ↦ excess α (vseq k)) (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ max α B - α)
    (fun k ↦ (excess_integrable (hu k) hc α).aestronglyMeasurable)
    (integrableOn_const measure_ball_lt_top.ne) (by
      intro k
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [Real.norm_of_nonneg (excess_nonneg _ _ _)]
      exact sub_le_sub (clip_le_iff.mpr ⟨le_max_left _ _,(hb k _ hz).trans
        (WithBot.coe_le_coe.mpr (le_max_right _ _))⟩) le_rfl)
    (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_lt_of_limsup_lt
        ((hl _ hz).trans_lt (WithBot.coe_lt_coe.mpr ha))
        (isBoundedUnder_of_eventually_le (Eventually.of_forall fun k ↦ hb k z hz))] with k hk
      exact (sub_eq_zero.mpr (le_antisymm (clip_le_iff.mpr ⟨le_rfl,hk.le⟩)
        (floor_le _ _ _))).symm))

/-- Uniformity on the whole inner disk, including its boundary. -/
theorem mini_exercise_9_7_ii (hu : ∀ k,SubharmonicOn (vseq k) (ball 0 r))
    (hρ : ρ < R) (hr : R < r) (hb : ∀ k,∀ z ∈ ball (0 : ℂ) R,vseq k z ≤ B)
    (hl : ∀ z ∈ ball (0 : ℂ) r,limsup (fun k ↦ vseq k z) atTop ≤ A) (ha : A < α) :
    ∃ N : ℕ,0 < N ∧ ∀ k > N,∀ z ∈ closedBall (0 : ℂ) ρ,vseq k z ≤ α := by
  obtain ⟨a,h1,h2⟩ := exists_between ha
  let δ := (R-ρ)/2
  have hd : 0 < δ := by unfold δ;linarith
  have he := excess_limit hu hr hb (fun x hx ↦ hl x (ball_subset_ball hr.le hx)) h1
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds
    (show 0 < π * δ^2 * (α-a) by have := sub_pos.mpr h2;positivity)))
  refine ⟨N+1,by omega,?_⟩
  intro k hk z hz
  have hs : closedBall z δ ⊆ ball (0 : ℂ) R := by
    intro x hx
    apply mem_ball.mpr
    have h := mem_closedBall.mp hx
    unfold δ at h
    linarith [dist_triangle x z 0,mem_closedBall.mp hz]
  have e := (excess_bound (hu k) (closedBall_subset_ball hr) hd hs a).trans_lt (hN k (by omega))
  have e' := lt_of_mul_lt_mul_left e (by positivity)
  unfold excess at e'
  exact (le_clip a _ _).trans (WithBot.coe_le_coe.mpr (by linarith))

end ANNS.OneVariable
