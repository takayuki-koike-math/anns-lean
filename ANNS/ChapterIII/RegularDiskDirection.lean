module

public import ANNS.ChapterIII.LocalParametrization
public import ANNS.ChapterIII.DiskBoundaryLimit

/-! # ANNS III.2.90. A complex line disk meeting the exceptional hypersurface only possibly at its center, also for a zero-dimensional base. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Maximum

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent ComplexGeometry

variable {n m : ℕ} {U : Set (H n)} {f : H n → WithBot ℝ} {G : H n → ℝ}
    {D : Set ℂ} {z : ℂ} {ε r : ℝ} {γ : ℂ → H n}

open Parametrization Oka.FiniteMap

variable {Z : Set (H n)} {π₀ : H n → H m} {W : Set (H m)}
    {d : H m → ℂ} {b : ℂ → H m} {q : ℕ}

theorem regular_disk (hw : W ∈ 𝓝 (0 : H m)) (ha : AnalyticAt ℂ d 0)
    (hd : ∃ᶠ y in 𝓝 0,d y ≠ 0) :
    ∃ b : ℂ → H m,b 0 = 0 ∧ (∀ z,AnalyticAt ℂ b z) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → b z ∈ W) ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 0 → d (b z) ≠ 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hw ha.eventually_analyticAt)
  obtain ⟨y,hy,hy'⟩ := (hd.and_eventually (isOpen_ball.eventually_mem
    (mem_ball_self (half_pos hr)))).exists
  let a (t : ℂ) := t • y
  have h0 : a 0 = 0 := zero_smul _ _
  have hc (z : ℂ) : AnalyticAt ℂ a z := analyticAt_id.smul analyticAt_const
  have h₀ : (0 : ℂ) ∈ ball 0 2 := mem_ball_self (by norm_num)
  have hf : AnalyticOnNhd ℂ (d ∘ a) (ball 0 2) := by
    intro z hz
    have h : a z ∈ ball (0 : H m) r := by
      rw [mem_ball,dist_zero_right] at hz hy' ⊢
      unfold a
      rw [norm_smul]
      nlinarith [norm_nonneg y]
    exact (show AnalyticAt ℂ d (a z) from (hs h).2).comp (hc z)
  have hn : ∀ᶠ t in 𝓝[≠] (0 : ℂ), d (a t) ≠ 0 := by
    rcases (hf 0 h₀).eventually_eq_zero_or_eventually_ne_zero with h | h
    · have he : EqOn (d ∘ a) (fun _ ↦ 0) (ball 0 2) :=
        hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
          (convex_ball _ _).isPreconnected h₀ h
      exact (hy (by simpa [a] using he (show (1 : ℂ) ∈ ball 0 2 by norm_num [mem_ball]))).elim
    exact h
  rw [eventually_nhdsWithin_iff] at hn
  have hm : ∀ᶠ t in 𝓝 (0:ℂ),a t ∈ W :=
    (hc 0).continuousAt.eventually (show W ∈ 𝓝 (a 0) by rwa [h0])
  obtain ⟨s,hs',hss⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hm.and hn)
  have he (z : ℂ) (hz : ‖z‖ ≤ 1) : z * (s : ℂ) ∈ closedBall 0 s := by
    rw [mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs']
    exact mul_le_of_le_one_left hs'.le hz
  refine ⟨fun z ↦ a (z * (s : ℂ)),by simp [h0],fun _ ↦
    (hc _).comp (analyticAt_id.mul analyticAt_const),fun z hz ↦ (hss (he z hz)).1,?_⟩
  exact fun z hz hne ↦ (hss (he z hz)).2 (mul_ne_zero hne (by exact_mod_cast hs'.ne'))

end ANNS.ChapterIII.Plurisubharmonic.Maximum
