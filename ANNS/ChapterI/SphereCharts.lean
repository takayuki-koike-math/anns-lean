module

public import ANNS.ChapterI.DiscSections
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-! # Exercise I.6. The reciprocal chart on the Riemann sphere -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

open Metric Complex
open ANNS.AnnularCauchy
open scoped ContDiff
namespace ANNS.SphereDifference

open Bornology

abbrev P := OnePoint ℂ

def zChart : ℂ → P := OnePoint.some

def wChart (w : ℂ) : P := if w=0 then OnePoint.infty else zChart w⁻¹

theorem w_zero : wChart 0=OnePoint.infty := by simp [wChart]

theorem overlap {z : ℂ} (hz : z ≠ 0) : wChart z⁻¹=zChart z := by
  simp [wChart,hz]

def reciprocal : P → P := OnePoint.rec (zChart 0) wChart

theorem reciprocal_sq : Involutive reciprocal := by
  intro x
  induction x using OnePoint.rec with
  | infty => exact w_zero
  | coe z =>
    change reciprocal (wChart z)=zChart z
    by_cases hz : z=0
    · rw [hz,w_zero];rfl
    rw [wChart,ite_eq_right hz]
    exact overlap hz

theorem w_continuous : Continuous wChart := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w=0
  · subst w
    apply continuousWithinAt_compl_self.mp
    unfold ContinuousWithinAt
    rw [w_zero]
    have ht : Tendsto zChart (cobounded ℂ) (𝓝 OnePoint.infty) := by
      rw [cobounded_eq_cocompact,← coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    apply (ht.comp tendsto_inv₀_nhdsNE_zero).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (ite_eq_right (show z ≠ 0 from hz)).symm
  · have hu : ContinuousAt zChart w⁻¹ := OnePoint.continuous_coe.continuousAt
    apply (hu.comp (continuousAt_inv₀ hw)).congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hw] with z hz
    exact ite_eq_right hz

def swapHomeo : P ≃ₜ P := by
  have hc : Continuous reciprocal := by
    rw [OnePoint.continuous_iff]
    refine ⟨?_,w_continuous⟩
    rw [coclosedCompact_eq_cocompact,← cobounded_eq_cocompact]
    apply ((OnePoint.continuous_coe.tendsto (0:ℂ)).comp tendsto_inv₀_cobounded).congr'
    filter_upwards [show ({0} : Set ℂ)ᶜ ∈ cobounded ℂ from isBounded_singleton] with z hz
    exact (ite_eq_right (show z ≠ 0 from hz)).symm
  exact ⟨⟨reciprocal,reciprocal,reciprocal_sq,reciprocal_sq⟩,hc,hc⟩

theorem open_z : IsOpenEmbedding zChart := OnePoint.isOpenEmbedding_coe

theorem open_w : IsOpenEmbedding wChart :=
  swapHomeo.isOpenEmbedding.comp open_z

variable {r R : ℝ}

theorem sphere_cover (hr : 0<r) (h : r<R) :
    zChart '' ball 0 R ∪ wChart '' ball 0 r⁻¹ = univ := by
  apply eq_univ_of_forall
  intro x
  induction x using OnePoint.rec with
  | infty => exact .inr ⟨0,mem_ball_self (inv_pos.mpr hr),w_zero⟩
  | coe z =>
    by_cases hz : ‖z‖<R
    · exact .inl ⟨z,by rwa [mem_ball,dist_zero_right],rfl⟩
    have hu := h.trans_le (le_of_not_gt hz)
    exact .inr ⟨z⁻¹,inv_mem_disc hr hu,overlap (norm_pos_iff.mp (hr.trans hu))⟩

theorem sphere_overlap (hr : 0<r) (R : ℝ) :
    zChart '' ball 0 R ∩ wChart '' ball 0 r⁻¹ = zChart '' annulus r R := by
  ext x
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,⟨w,hw,he⟩⟩
    have hn : w≠0 := by
      rintro rfl
      rw [w_zero] at he
      exact OnePoint.infty_ne_coe z he
    rw [wChart,ite_eq_right hn] at he
    obtain rfl := open_z.injective he
    exact ⟨_,⟨inv_mem_exterior hr hw hn,by rwa [mem_ball,dist_zero_right] at hz⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,(leftCoord (⟨z,hz⟩ : annulus r R)).property,rfl⟩,
      ⟨z⁻¹,inv_mem_disc hr hz.1,overlap (norm_pos_iff.mp (hr.trans hz.1))⟩⟩

end ANNS.SphereDifference
