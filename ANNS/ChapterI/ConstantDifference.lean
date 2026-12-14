module

public import ANNS.ChapterI.HolomorphicDifference
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Exercise I.6. Connected annulus and locally constant functions -/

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

variable {r R : ℝ}

theorem connected_annulus (hr : 0<r) (h : r<R) : IsConnected (annulus r R) := by
  let f (p : ℝ × ℂ) := p.1 • p.2
  have hd : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank,Complex.finrank_real_complex]
    norm_num
  have he : annulus r R=f '' (Ioo r R ×ˢ sphere (0 : ℂ) 1) := by
    ext z
    constructor
    · intro hz
      have hp : 0 < ‖z‖ := hr.trans hz.1
      refine ⟨(‖z‖, ‖z‖⁻¹ • z),⟨hz,?_⟩,smul_inv_smul₀ hp.ne' _⟩
      change (‖z‖⁻¹ • z) ∈ sphere (0 : ℂ) 1
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
    · rintro ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
      change t ∈ Ioo r R at ht
      change x ∈ sphere (0 : ℂ) 1 at hx
      rw [mem_sphere,dist_zero_right] at hx
      change ‖t • x‖ ∈ Ioo r R
      rwa [norm_smul,hx,mul_one,Real.norm_eq_abs,abs_of_pos (hr.trans ht.1)]
  rw [he]
  exact ((isConnected_Ioo h).prod (isConnected_sphere hd 0 zero_le_one)).image f
    (continuous_fst.smul continuous_snd).continuousOn

theorem constant_space {s : Set ℂ} (hs : IsConnected s) (u : space .locallyConstant s) :
    ∃ c : ℂ, u=const .locallyConstant s c := by
  obtain ⟨z,hz⟩ := hs.nonempty
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs.isPreconnected
  obtain ⟨f,hf,e⟩ := u.property
  have hl : IsLocallyConstant u.val := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have ht : Tendsto (fun y : s ↦ (y:ℂ)) (𝓝 x) (𝓝 (x:ℂ)) := continuous_subtypeVal.tendsto x
    filter_upwards [ht.eventually (show ∀ᶠ y in 𝓝 (x:ℂ), f y=f x from hf _ x.property)] with y hy
    rw [e,e];exact hy
  exact ⟨u.val ⟨z,hz⟩,Subtype.ext (funext fun x ↦ hl.apply_eq_of_preconnectedSpace x ⟨z,hz⟩)⟩

theorem constant_surjective (hr : 0<r) (h : r<R) :
    Surjective (delta .locallyConstant hr R) := by
  intro u
  obtain ⟨c,rfl⟩ := constant_space (connected_annulus hr h) u
  refine ⟨(const _ _ 0,const _ _ c),Subtype.ext (funext fun z ↦ ?_)⟩
  change -(0:ℂ)+c=c
  simp

theorem constant_cokernel (hr : 0<r) (h : r<R) :
    Subsingleton (space .locallyConstant (annulus r R) ⧸
      LinearMap.range (delta .locallyConstant hr R)) :=
  Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr (constant_surjective hr h))

end ANNS.SphereDifference
