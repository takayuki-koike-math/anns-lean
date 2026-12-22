module

public import ANNSUedaBridge.CylinderCutBounds

/-! # ANNS III.3.12. Horizontal restriction of holomorphic corrections. -/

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


def point (y x : ℝ) : ℂ := x + y * I
@[simp] theorem point_re (y x : ℝ) : (point y x).re = x := by simp [point]
@[simp] theorem point_im (y x : ℝ) : (point y x).im = y := by simp [point]
@[simp] theorem point_eq (z : ℂ) : point z.im z.re = z := re_add_im z

/-- Decay of a holomorphic correction on a half plane with lower edge at −b. -/
structure Decay (M b : ℝ) (F : ℂ → ℂ) : Prop where
  reg : ∀ z : ℂ, -b ≤ z.im → AnalyticAt ℂ F z
  bound : ∀ z : ℂ, -b ≤ z.im → ‖F z‖ ≤ M * Real.exp (-z.im)

theorem Decay.mono (d : Decay M b F) (h : M ≤ N) (u : a ≤ b) : Decay N a F := by
  refine ⟨fun z hz => d.reg z (by linarith),fun z hz => (d.bound z (by linarith)).trans ?_⟩
  gcongr

theorem Decay.differentiates (d : Decay M 0 F) (hy : 0 ≤ y) (x : ℝ) :
    HasDerivAt (fun t => F (point y t)) (deriv F (point y x)) x := by
  have h := (d.reg (point y x) (by simpa)).differentiableAt.hasDerivAt
  have he : HasDerivAt (fun z : ℂ => F (z + y*I)) (deriv F (point y x)) x := by
    simpa only [comp_def,mul_one] using h.comp (x:ℂ) ((hasDerivAt_id' _).add_const ((y:ℂ)*I))
  exact he.comp_ofReal

theorem Decay.on_row (d : Decay M 0 F) (hy : 0 ≤ y) (x : ℝ) :
    ‖F (point y x)‖ ≤ M * envelope y := by
  simpa [envelope,abs_of_nonneg hy] using d.bound (point y x) (by simpa)

theorem horizontal_holomorphic (d : Decay M 0 F) (e : Decay M 0 (deriv F))
    (p : Decay M 0 (deriv (deriv F))) (hy : 0 ≤ y) :
    Horizontal (M * envelope y) (fun x => F (point y x)) :=
  ⟨d.on_row hy,fun x => deriv F (point y x),fun x => deriv (deriv F) (point y x),
    d.differentiates hy,e.differentiates hy,
    continuous_iff_continuousAt.mpr (fun x => (p.differentiates hy x).continuousAt),
    e.on_row hy,p.on_row hy⟩

end Renormalization
end
end ANNS.ChapterIII.Dynamics
