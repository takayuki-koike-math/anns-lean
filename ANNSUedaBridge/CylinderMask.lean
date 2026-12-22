module

public import ANNSUedaBridge.CylinderDerivative

/-! # ANNS III.3.12. Turning on the analytic modification above the seam. -/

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
open scoped ContDiff
open Complex


def masked (F : ℂ → ℂ) (y x : ℝ) : ℂ :=
  Real.smoothTransition y * F (point (max 0 y) x)

theorem masked_low (F : ℂ → ℂ) (hy : y ≤ 0) (x : ℝ) : masked F y x = 0 := by
  simp [masked,Real.smoothTransition.zero_of_nonpos hy]

theorem masked_high (F : ℂ → ℂ) (hy : 1 ≤ y) (x : ℝ) :
    masked F y x = F (point y x) := by
  simp [masked,Real.smoothTransition.one_of_one_le hy,max_eq_right (zero_le_one.trans hy)]

theorem Decay.masked_cont (d : Decay M 0 F) : Continuous (uncurry (masked F)) := by
  have h : Continuous (fun p : ℝ × ℝ => point (max 0 p.1) p.2) := by
    unfold point
    fun_prop
  have hc : Continuous (fun p : ℝ × ℝ => F (point (max 0 p.1) p.2)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (d.reg _ (by simp)).continuousAt.comp h.continuousAt
  exact (continuous_ofReal.comp
    ((Real.smoothTransition.contDiff (n := ⊤)).continuous.comp continuous_fst)).mul hc

def localized (f : ℝ → ℂ) (F : ℂ → ℂ) (y x : ℝ) := f x * masked F y x

theorem Profile.localize (p : Profile N f) (hm : 0 ≤ M) (d : Decay M 0 F)
    (e : Decay M 0 (deriv F)) (u : Decay M 0 (deriv (deriv F))) :
    Patch (4*N*M) (localized f F) := by
  refine p.patch hm d.masked_cont ?_
  intro y
  rcases le_total y 0 with hy | hy
  · rw [show masked F y = fun _ => 0 from funext (masked_low F hy)]
    exact Horizontal.zero (mul_nonneg hm (envelope_pos y).le)
  have h : ‖(Real.smoothTransition y:ℂ)‖ ≤ 1 := by
    rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  unfold masked
  rw [max_eq_right hy]
  exact (horizontal_holomorphic d e u hy).scale h

end Renormalization
end
end ANNS.ChapterIII.Dynamics
