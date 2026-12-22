module

public import ANNSUedaBridge.CylinderMode

/-! # ANNS III.3.12. Uniform end limits of the modes solving ∂̄. -/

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


open Complex

def topEnd : Filter ℂ := comap Complex.im atTop
theorem im_limit : Tendsto Complex.im topEnd atTop := tendsto_comap
instance topEnd_neBot : topEnd.NeBot := by
  have h : Tendsto (fun x : ℝ => (x:ℂ)*I) atTop topEnd :=
    tendsto_comap_iff.mpr (by simpa [Function.comp_def] using! (tendsto_id (α := ℝ)))
  exact h.neBot

theorem correction_limit (d : Decays f M) (k : ℝ) :
    ∃ c : ℂ, Tendsto (mode k (correction k f)) topEnd (𝓝 c) := by
  by_cases hk : k = 0
  · subst k
    refine ⟨-2*I*(∫ t, f t),?_⟩
    rw [show mode 0 (correction 0 f) = fun z => -2*I*solve 0 f z.im by
      ext1 z; simp [mode,wave,correction]]
    exact ((zero_limit d).comp im_limit).const_mul (-2*I)
  refine ⟨0,?_⟩
  have ht := ((solve_limit d hk).comp im_limit).const_mul (-2*I)
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [mode_norm]
  exact tendsto_zero_iff_norm_tendsto_zero.mp ht

end Renormalization
end
end ANNS.ChapterIII.Dynamics
