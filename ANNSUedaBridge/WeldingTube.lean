module

public import ANNSUedaBridge.WeldingHomeomorph

/-! # ANNS III.3.11. An injective holomorphic collar from one boundary component. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

theorem separated (t : AnalyticAt ℂ f x) (p : deriv f x ≠ 0)
    (s : ContinuousAt f y) (v : f x = f y → x = y) :
    ∀ᶠ z : ℂ × ℂ in 𝓝 (x,y), f z.1 = f z.2 → z.1 = z.2 := by
  by_cases h : f x = f y
  · obtain rfl := v h
    have a := t.hasStrictDerivAt.eventually_left_inverse p
    filter_upwards [continuous_fst.continuousAt.eventually a,
      continuous_snd.continuousAt.eventually a] with w u r b
    exact u.symm.trans ((congrArg _ b).trans r)
  have h₁ : Tendsto (@Prod.fst ℂ ℂ) (𝓝 (x,y)) (𝓝 x) := continuous_fst.continuousAt
  have h₂ : Tendsto (@Prod.snd ℂ ℂ) (𝓝 (x,y)) (𝓝 y) := continuous_snd.continuousAt
  have a := (t.continuousAt.tendsto.comp h₁).prodMk_nhds (s.tendsto.comp h₂)
  have b := a.eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds h)
  exact b.mono (fun _ u e => (u e).elim)

theorem tube (a : AnalyticOnNhd ℂ f rim) (b : ∀ x ∈ rim, deriv f x ≠ 0)
    (h : InjOn f rim) : ∃ V, IsOpen V ∧ rim ⊆ V ∧ InjOn f V := by
  let v := {p : ℂ × ℂ | f p.1 = f p.2 → p.1 = p.2}
  have p : rim ×ˢ rim ⊆ interior v := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact mem_interior_iff_mem_nhds.mpr
      (separated (a x hx) (b x hx) (a y hy).continuousAt (h hx hy))
  obtain ⟨U,V,hU,hV,u,w,q⟩ := generalized_tube_lemma rim_compact rim_compact
    isOpen_interior p
  exact ⟨U ∩ V,hU.inter hV,subset_inter u w,fun x hx y hy =>
    (show (x,y) ∈ v from interior_subset (q ⟨hx.1,hy.2⟩))⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
