module

public import ANNSUedaBridge.CylinderProfile

/-! # ANNS III.3.12. Multiplication by a fixed cutoff. -/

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
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory


structure Horizontal (N : ℝ) (g : ℝ → ℂ) : Prop where
  value : ∀ x, ‖g x‖ ≤ N
  derivatives : ∃ (u v : ℝ → ℂ), (∀ x, HasDerivAt g (u x) x) ∧
    (∀ x, HasDerivAt u (v x) x) ∧ Continuous v ∧
    (∀ x, ‖u x‖ ≤ N) ∧ (∀ x, ‖v x‖ ≤ N)

theorem Profile.mul (d : Profile M f) (e : Horizontal N g) :
    Window (fun x => f x * g x) (4*M*N) := by
  have hd := (contDiff_infty_iff_deriv.mp d.smooth).2
  have he := (contDiff_infty_iff_deriv.mp hd).2
  have df := (contDiff_infty_iff_deriv.mp d.smooth).1
  have dd := (contDiff_infty_iff_deriv.mp hd).1
  have hn := (norm_nonneg _).trans (e.value 0)
  have hm := d.pos
  have prod (x y : ℂ) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ N) : ‖x*y‖ ≤ M*N := by
    rw [norm_mul]
    gcongr
  obtain ⟨u,v,hu,hv,hc,bu,bv⟩ := e.derivatives
  refine ⟨fun x => (prod _ _ (d.value x) (e.value x)).trans ?_,
    fun x hx => ?_,fun x => deriv f x * g x + f x * u x,fun x =>
    (deriv (deriv f) x * g x + deriv f x * u x) + (deriv f x * u x + f x * v x),
    fun x => (df x).hasDerivAt.mul (hu x),fun x =>
      ((dd x).hasDerivAt.mul (hu x)).add ((df x).hasDerivAt.mul (hv x)),?_,fun x hx => ?_,
      fun x => ?_⟩
  · nlinarith
  · simp only [(d.off x hx).eq_of_nhds,Pi.zero_apply,zero_mul]
  · exact ((he.continuous.mul (continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt)).add
      (hd.continuous.mul (continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt))).add
      ((hd.continuous.mul (continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt)).add
        (d.smooth.continuous.mul hc))
  · simp only [(d.off x hx).eq_of_nhds,(profile_deriv d.off x hx).eq_of_nhds,
      Pi.zero_apply,zero_mul,add_zero]
  · apply (norm_add_le _ _).trans
    apply (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
    linarith only [prod _ _ (d.second x) (e.value x),prod _ _ (d.first x) (bu x),
      prod _ _ (d.value x) (bv x)]

end Renormalization
end
end ANNS.ChapterIII.Dynamics
