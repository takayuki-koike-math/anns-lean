module

public import ANNSUedaBridge.HermanMirrorFrame

/-! # ANNS III.3.11. From a controlled interpolation to a holomorphic period chart. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization Complex
open scoped ComplexConjugate NNReal
variable {A M N r u v : ℝ} {z w a b c d : ℂ} {F G H J U V : ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
variable {T : CircleDeg1Liftˣ} {K : ℂ → ℂ}

theorem Stitch.hol (u : Stitch T U J F G r M) (p : UnitCorrection (r+100) M F G K) :
    AnalyticOnNhd ℂ (J ∘ K) (core r) := by
  have l : DifferentiableOn ℂ (J ∘ K) (core r) := by
    intro z h
    have i := u.maps p h
    exact (p.pullback z J
      (local_reflect u.mirror (u.ratio _ i) (u.ratio _ (frame_conj i)))).differentiableWithinAt
  exact fun _ h => l.analyticAt ((core_open r).mem_nhds h)

theorem Stitch.period (u : Stitch T U J F G r M) (p : UnitCorrection (r+100) M F G K) :
    PeriodChart T U (J ∘ K) r := by
  refine ⟨fun z => ?_,fun z l h m => u.hol p z ⟨l,h,m⟩,fun x _ => ?_,?_⟩
  · apply (norm_sub_le_norm_sub_add_norm_sub _ (K z) _).trans
    rw [comp_apply]
    linarith only [u.near (K z),p.near z,u.small]
  · have t := u.mirror (K x)
    rw [← p.mirror,conj_ofReal] at t
    exact conj_eq_iff_im.mp t.symm
  filter_upwards [Ioo_mem_nhds (show (-1/16:ℝ)<0 by norm_num)
    (by norm_num : (0:ℝ)<1/16)] with x h
  have a := abs_le.mp ((abs_re_le_norm _).trans ((p.near x).trans u.small))
  rw [sub_re,ofReal_re] at a
  rw [comp_apply,comp_apply,p.shift,p.real x]
  exact u.seam _ (abs_lt.mpr (by constructor <;> linarith [h.1,h.2]))

theorem Stitch.exists_chart (u : Stitch T U J F G r M) (s : 1 ≤ r) :
    ∃ B, PeriodChart T U B r := by
  have v : M ≤ 1/16 := by
    nlinarith [u.small,u.first.nonneg]
  obtain ⟨K,p⟩ := unit_correction (by linarith : 0 < r+100) u.first u.second v
  exact ⟨_,u.period p⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
