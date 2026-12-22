module

public import ANNSUedaBridge.CylinderWindow

/-! # ANNS III.3.12. Uniform bounds on all the horizontal Fourier coefficients. -/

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


/-- A C² patch supported in the horizontal window [−1/2, 1/2]. -/
structure Window (f : ℝ → ℂ) (M : ℝ) : Prop where
  size : ∀ x, ‖f x‖ ≤ M
  off : ∀ x, 1/2 ≤ |x| → f x = 0
  derivs : ∃ g h : ℝ → ℂ, (∀ x, HasDerivAt f (g x) x) ∧
    (∀ x, HasDerivAt g (h x) x) ∧ Continuous h ∧
    (∀ x, 1/2 ≤ |x| → g x = 0) ∧ (∀ x, ‖h x‖ ≤ M)

theorem Window.cont (d : Window f M) : Continuous f := by
  obtain ⟨_,_,h,_⟩ := d.derivs
  exact continuous_iff_continuousAt.mpr fun x => (h x).continuousAt

def sample (A : ℝ) (f : ℝ → ℂ) (n : ℤ) : ℂ := (1/A) • window (freq A n) f

theorem Window.sample_bound (d : Window f M) (hA : 1 ≤ A) (n : ℤ) :
    ‖sample A f n‖ ≤ 8*M*mass A n := by
  obtain ⟨g,h,hg,hh,hc,ho,hb⟩ := d.derivs
  have hp : 0 < A := zero_lt_one.trans_le hA
  rw [sample,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),one_div,inv_mul_eq_div]
  exact mass_bound hA (norm_nonneg _) (window_bound d.size _)
    ((window_second _ hg hh hc d.off ho).symm.trans_le (window_bound hb _))

theorem Window.summable (d : Window f M) (hA : 1 ≤ A) : Summable (sample A f) :=
  .of_norm_bounded (mass_scale (zero_lt_one.trans_le hA)
    ((norm_nonneg _).trans (d.size 0))).1 (d.sample_bound hA)

end Renormalization
end
end ANNS.ChapterIII.Dynamics
