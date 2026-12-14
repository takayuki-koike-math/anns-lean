module

public import ANNS.ChapterI.SubharmonicClipping
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! # Local submeans imply comparison on a closed disk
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

open scoped ComplexConjugate

theorem circle_norm (c : ℂ) (r : ℝ) :
    circleAverage (fun z : ℂ ↦ ‖z‖ ^ 2) c r = ‖c‖ ^ 2 + r ^ 2 := by
  let f := fun z : ℂ ↦ (r : ℂ)^2 - (‖c‖ : ℂ)^2 + 2 * (z * conj c)
  have ha : HarmonicOnNhd (fun z ↦ (f z).re) (closedBall c |r|) :=
    fun z _ ↦ (show AnalyticAt ℂ f z by unfold f;fun_prop).harmonicAt_re
  have e (z : ℂ) : (f z).re = r^2 + ‖z‖^2 - ‖z-c‖^2 := by
    simp only [f,Complex.add_re,Complex.sub_re,Complex.ofReal_re,← Complex.ofReal_pow,
      two_mul,Complex.sq_norm,Complex.normSq_sub]
    ring
  rw [circleAverage_congr_sphere (f₂ := fun z ↦ (f z).re) (by
    intro z hz
    change ‖z‖ ^ 2 = (f z).re
    rw [e,show ‖z-c‖ = |r| from mem_sphere_iff_norm.mp hz,sq_abs]
    ring),ha.circleAverage_eq]
  simp [e,add_comm]

theorem weak_maximum {g : ℂ → ℝ}
    (hg : UpperSemicontinuousOn g (closedBall c R))
    (h : ∀ x ∈ ball c R,∀ ε : ℝ,0 < ε → ∃ r : ℝ,0 < r ∧ closedBall x r ⊆ ball c R ∧
      CircleIntegrable g x r ∧ g x < circleAverage g x r + ε * r^2)
    (hS : ∀ x ∈ sphere c R,g x ≤ 0) (hz : z ∈ closedBall c R) : g z ≤ 0 := by
  suffices ∀ ε : ℝ,0 < ε → g z + ε * ‖z‖^2 ≤ ε * (R + ‖c‖)^2 by
    have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h1 := (tendsto_const_nhds (x := g z)).add (h0.mul_const (‖z‖^2))
    have h2 := h0.mul_const ((R + ‖c‖)^2)
    simpa using le_of_tendsto_of_tendsto h1 h2 (eventually_mem_nhdsWithin.mono this)
  intro ε hε
  let p := fun x : ℂ ↦ ε * ‖x‖ ^ 2
  have hp : Continuous p := by unfold p;fun_prop
  obtain ⟨x,hx,hmax⟩ := (hg.add hp.continuousOn.upperSemicontinuousOn).exists_isMaxOn
    ⟨z,hz⟩ (isCompact_closedBall _ _)
  rcases (mem_closedBall.mp hx).eq_or_lt with he|hi
  · apply (show (g+p) z ≤ (g+p) x from hmax hz).trans
    have hn : ‖x‖ ≤ R + ‖c‖ := by
      rw [← he,dist_eq_norm]
      simpa using norm_add_le (x-c) c
    exact (add_le_of_nonpos_left (hS x he)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hε.le)
  · obtain ⟨r,hr,hs,hgi,hg'⟩ := h x hi ε hε
    have hpi : CircleIntegrable p x r := hp.continuousOn.circleIntegrable'
    have hm := circleAverage_mono (hgi.add hpi) (circleIntegrable_const ((g+p) x) x r)
      (fun y hy ↦ hmax (ball_subset_closedBall (hs (sphere_subset_closedBall
        (show y ∈ sphere x r by rwa [abs_of_pos hr] at hy)))))
    have hpe : circleAverage p x r = ε * (‖x‖^2 + r^2) := by
      change circleAverage (ε • fun y : ℂ ↦ ‖y‖^2) x r = _
      rw [circleAverage_smul,circle_norm];rfl
    rw [circleAverage_add hgi hpi,circleAverage_const,hpe,Pi.add_apply] at hm
    unfold p at hm
    exfalso
    nlinarith

theorem submean_maximum {g : ℂ → ℝ}
    (hg : UpperSemicontinuousOn g (closedBall c R))
    (h : ∀ x ∈ ball c R,∀ᶠ r in 𝓝[>] (0 : ℝ),
      CircleIntegrable g x r ∧ g x ≤ circleAverage g x r)
    (hS : ∀ x ∈ sphere c R,g x ≤ 0) (hz : z ∈ closedBall c R) : g z ≤ 0 := by
  refine weak_maximum hg ?_ hS hz
  intro x hx ε hε
  obtain ⟨r,⟨hr,hs⟩,hgi,hg'⟩ :=
    ((small_discs (isOpen_ball.mem_nhds hx)).and (h x hx)).exists
  exact ⟨r,hr,hs,hgi,lt_add_of_le_of_pos hg' (mul_pos hε (sq_pos_of_pos hr))⟩

theorem SubharmonicOn.compare (hu : SubharmonicOn u U) (hs : closedBall c R ⊆ U)
    (hv : HarmonicOnNhd v (ball c R)) (hl : UpperSemicontinuousOn (-v) (closedBall c R))
    (h : ∀ x ∈ sphere c R,clip b u x ≤ v x) (hz : z ∈ closedBall c R) : clip b u z ≤ v z := by
  have hg : UpperSemicontinuousOn (clip b u - v) (closedBall c R) := by
    rw [sub_eq_add_neg]
    exact ((upper_clip hu.upper _).mono hs).add hl
  apply sub_nonpos.mp
  refine submean_maximum hg ?_ (fun x hx ↦ sub_nonpos.mpr (h x hx)) hz
  intro x hx
  have hn := isOpen_ball.mem_nhds hx
  filter_upwards [small_discs hn,hu.clip_mean (mem_of_superset hn
    (ball_subset_closedBall.trans hs)) b] with r hr hi
  have h' := hv.mono (show closedBall x |r| ⊆ ball c R by rw [abs_of_pos hr.1];exact hr.2)
  have ha := clip_integrable hu.upper hr.1.le
    (sphere_subset_closedBall.trans (hr.2.trans (ball_subset_closedBall.trans hs))) b
  have hb : CircleIntegrable v x r :=
    (h'.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
  refine ⟨ha.sub hb,?_⟩
  rw [circleAverage_sub ha hb,h'.circleAverage_eq]
  exact sub_le_sub hi le_rfl

end ANNS.OneVariable
