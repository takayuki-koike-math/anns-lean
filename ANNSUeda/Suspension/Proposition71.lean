module

public import ANNSUeda.Suspension.SeamConjugacy

/-! # ANNS IV.7. The marked classification of elliptic suspensions. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}
variable {T : Data} {F : S.Surface → T.Surface} {h k : ℂ → ℂ}

theorem fiber_inverse (e : S.τ = T.τ) (b : S.Over T F) {G : T.Surface → S.Surface}
    (c : T.Over S G) (h : ∀ x ∈ S.center,G ∘ F =ᶠ[𝓝 x] id) :
    T.restrictFiber S G 0 ∘ S.restrictFiber T F 0 =ᶠ[𝓝 (0:ℂ)] id := by
  have hh := S.restriction_tendsto e b
  have hx := (S.point_center S.zero).mpr rfl
  have hp : ContinuousAt (fun w => S.point (0,w)) (0:ℂ) :=
    (S.point_hol S.zero).continuousAt.comp (f := fun w => (0,w))
      (continuousAt_const.prodMk continuousAt_id)
  apply S.point_fiber_eq ((T.restriction_tendsto e.symm c).comp hh) tendsto_id
  filter_upwards [hp.eventually (h _ hx),S.fiber_transport e b S.zero_strip,
    hh.eventually (T.fiber_transport e.symm c T.zero_strip)] with w hw h1 h2
  simp only [comp_apply,id_eq,h1] at hw
  exact h2.symm.trans hw

theorem conjugate_of_isomorphic (e : S.τ = T.τ) (d : S.Isomorphic T) : S.Conjugate T := by
  obtain ⟨F,G,b,c,h,_⟩ := d
  have hf := S.fiber_analytic e b S.zero_strip
  have h0 := S.fiber_fixed e b S.zero_strip
  refine ⟨S.restrictFiber T F 0,hf,h0,?_,S.fiber_conjugacy e b⟩
  have hg : DifferentiableAt ℂ (T.restrictFiber S G 0) (S.restrictFiber T F 0 0) := by
    rw [h0]
    exact (T.fiber_analytic e.symm c T.zero_strip).differentiableAt
  have hr := (S.fiber_inverse e b c h).deriv_eq
  rw [deriv_comp _ hg hf.differentiableAt,(hasDerivAt_id (0:ℂ)).deriv] at hr
  intro hn
  rw [hn,mul_zero] at hr
  exact zero_ne_one hr

/-- Proposition IV.7.1, with source germ S and target germ T. Both
the projection and the foliation are part of the marked isomorphism. -/
theorem proposition_4_7_1 (e : S.τ = T.τ) :
    S.Isomorphic T ↔ S.Conjugate T :=
  ⟨S.conjugate_of_isomorphic e,S.isomorphic_of_conjugate e⟩

end Data

end
end ANNS.ChapterIV.Suspension
