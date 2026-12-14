module

public import ANNS.ChapterI.AnnularJump
public import ANNS.ChapterI.ExteriorCauchy

/-! # I.9.1 and Exercise I.6. Holomorphic splitting on the full two coordinate discs -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

open Metric Complex
namespace ANNS.AnnularCauchy

variable {r R a : ℝ} {f : ℂ → ℂ} {w z : ℂ}

def radius (r R : ℝ) (z : ℂ) := (max r ‖z‖+R)/2

theorem radius_mem (h : r<R) (hz : z ∈ ball (0 : ℂ) R) :
    radius r R z ∈ Ioo r R ∧ ‖z‖<radius r R z := by
  rw [mem_ball,dist_zero_right] at hz
  have hm := max_lt h hz
  have h₁ := le_max_left r ‖z‖
  have h₂ := le_max_right r ‖z‖
  unfold radius
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

def inner (r R : ℝ) (f : ℂ → ℂ) (z : ℂ) := cauchy f (radius r R z) z
def outer (r R : ℝ) (f : ℂ → ℂ) (w : ℂ) := exterior f (radius R⁻¹ r⁻¹ w)⁻¹ w

theorem inv_radius (hr : 0<r) (h : r<R) (hw : w ∈ ball (0 : ℂ) r⁻¹) :
    (radius R⁻¹ r⁻¹ w)⁻¹ ∈ Ioo r R ∧ ‖w‖<radius R⁻¹ r⁻¹ w := by
  obtain ⟨⟨hl,hu⟩,hm⟩ := radius_mem ((inv_lt_inv₀ (hr.trans h) hr).mpr h) hw
  have hp := (inv_pos.mpr (hr.trans h)).trans hl
  exact ⟨⟨(lt_inv_comm₀ hr hp).mpr hu,(inv_lt_comm₀ hp (hr.trans h)).mpr hl⟩,hm⟩

theorem inner_eq (hr : 0<r) (h : r<R) (hf : DifferentiableOn ℂ f (annulus r R))
    (ha : a ∈ Ioo r R) (hz : z ∈ ball (0 : ℂ) a) : inner r R f z=cauchy f a z := by
  obtain ⟨hm,hl⟩ := radius_mem h (ball_subset_ball ha.2.le hz)
  exact cauchy_move hr hf hm ha (.inl ⟨hl,by rwa [mem_ball,dist_zero_right] at hz⟩)

theorem outer_eq (hr : 0<r) (h : r<R) (hf : DifferentiableOn ℂ f (annulus r R))
    (ha : a ∈ Ioo r R) (hw : w ∈ ball (0 : ℂ) a⁻¹) : outer r R f w=exterior f a w := by
  have hp := hr.trans ha.1
  obtain ⟨hm,hl⟩ := inv_radius hr h (ball_subset_ball ((inv_lt_inv₀ hp hr).mpr ha.1).le hw)
  rw [mem_ball,dist_zero_right] at hw
  by_cases hn : w=0
  · simp [outer,hn,exterior_zero]
  have hpos := norm_pos_iff.mpr hn
  have h' : (radius R⁻¹ r⁻¹ w)⁻¹<‖w⁻¹‖ := by
    rw [norm_inv]
    exact (inv_lt_inv₀ (hpos.trans hl) hpos).mpr hl
  have h'' : a<‖w⁻¹‖ := by rw [norm_inv];exact (lt_inv_comm₀ hp hpos).mpr hw
  simp only [outer,exterior,hn,ite_false,cauchy_move hr hf hm ha (Or.inr ⟨h',h''⟩)]

theorem inner_holomorphic (hr : 0<r) (h : r<R) (hf : DifferentiableOn ℂ f (annulus r R)) :
    DifferentiableOn ℂ (inner r R f) (ball 0 R) := by
  intro z hz
  obtain ⟨hm,hl⟩ := radius_mem h hz
  have hd := cauchy_differentiable (hr.trans hm.1).le (circle_continuous hf hm) hl.ne
  apply DifferentiableAt.differentiableWithinAt
  apply hd.congr_of_eventuallyEq
  have hu : z ∈ ball (0 : ℂ) (radius r R z) := by rwa [mem_ball,dist_zero_right]
  filter_upwards [isOpen_ball.mem_nhds hu] with u hv
  exact inner_eq hr h hf hm hv

theorem outer_holomorphic (hr : 0<r) (h : r<R) (hf : DifferentiableOn ℂ f (annulus r R)) :
    DifferentiableOn ℂ (outer r R f) (ball 0 r⁻¹) := by
  intro w hw
  obtain ⟨hm,hl⟩ := inv_radius hr h hw
  have hn : ball (0 : ℂ) ((radius R⁻¹ r⁻¹ w)⁻¹)⁻¹ ∈ 𝓝 w := by
    apply isOpen_ball.mem_nhds
    rwa [mem_ball,dist_zero_right,inv_inv]
  have hd := (exterior_differentiable (hr.trans hm.1) (circle_continuous hf hm)).differentiableAt hn
  exact (hd.congr_of_eventuallyEq (Eventually.mono hn fun _ hu ↦ outer_eq hr h hf hm hu)).differentiableWithinAt

theorem outer_zero (r R : ℝ) (f : ℂ → ℂ) : outer r R f 0=0 := exterior_zero _ _

theorem split (hr : 0<r) (h : r<R) (hf : DifferentiableOn ℂ f (annulus r R))
    (hz : z ∈ annulus r R) : inner r R f z + outer r R f z⁻¹=f z := by
  have hn : z ≠ 0 := norm_pos_iff.mp (hr.trans hz.1)
  obtain ⟨a,ha,ha'⟩ := exists_between hz.1
  obtain ⟨b,hb,hb'⟩ := exists_between hz.2
  have hm : a ∈ Ioo r R := ⟨ha,ha'.trans hz.2⟩
  have hm' : b ∈ Ioo r R := ⟨hz.1.trans hb,hb'⟩
  have hw : z⁻¹ ∈ ball (0 : ℂ) a⁻¹ := by
    rw [mem_ball,dist_zero_right,norm_inv]
    exact (inv_lt_inv₀ (hr.trans hz.1) (hr.trans ha)).mpr ha'
  have hu : z ∈ ball (0 : ℂ) b := by rwa [mem_ball,dist_zero_right]
  rw [inner_eq hr h hf hm' hu,outer_eq hr h hf hm hw,exterior,ite_eq_right (inv_ne_zero hn),
    inv_inv,← sub_eq_add_neg]
  exact jump hr hf hm hm' ha' hb

end ANNS.AnnularCauchy
