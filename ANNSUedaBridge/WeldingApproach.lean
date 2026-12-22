module

public import ANNSUedaBridge.WeldingDirections

/-! # ANNS III.3.11. Directional slopes from the interior. -/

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

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

theorem approach_tendsto (hx : x ∈ rim) (ha : 0 < a.re) :
    Tendsto (approach x a) (𝓝[>] 0) (𝓝[inside \ {x}] x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,approach_mem hx ha⟩
  have t : Continuous (approach x a) := by unfold approach;fun_prop
  have e : approach x a 0 = x := by simp [approach]
  simpa only [e] using t.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto

theorem approach_identity (hx : x ∈ rim) (hy : y ∈ rim) (ha : 0 < a.re)
    {t : ℝ} (ht : 0 < t) (e : f x = y) :
    a*(x*slope f x (approach x a t)/y) =
      (1-f (approach x a t)/y)/(t:ℂ) := by
  have i := unit_ne hx
  have j := unit_ne hy
  have m : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have n : a ≠ 0 := fun p => by simp [p] at ha
  have w : approach x a t - x = -(t:ℂ)*a*x := by unfold approach; ring
  rw [slope_def_field,e,w]
  field_simp
  ring

theorem approach_nonneg (hx : x ∈ rim) (hy : f x ∈ rim) (ha : 0 < a.re)
    {t : ℝ} (ht : 0 < t) (p : f (approach x a t) ∈ inside) :
    0 ≤ (a*(x*slope f x (approach x a t)/f x)).re := by
  rw [approach_identity hx hy ha ht rfl,Complex.div_ofReal_re,Complex.sub_re,
    Complex.one_re]
  refine div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans ?_)) ht.le
  rw [norm_div,show ‖f x‖ = 1 from hy,div_one]
  exact p

end Welding
end
end ANNS.ChapterIII.Dynamics
