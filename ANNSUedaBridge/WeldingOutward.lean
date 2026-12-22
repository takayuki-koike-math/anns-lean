module

public import ANNSUedaBridge.WeldingJordanDisk

/-! # ANNS III.3.11. A punctured outward ray misses the closed disk image. -/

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

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}

def shift (y v : ℂ) (t : ℝ) := y + (t:ℂ)*v

@[simp] theorem shift_zero (y v : ℂ) : shift y v 0 = y := by simp [shift]

theorem shift_cont (y v : ℂ) : Continuous (shift y v) := by unfold shift; fun_prop

theorem shift_at (y v : ℂ) : Tendsto (shift y v) (𝓝[>] 0) (𝓝 y) := by
  simpa only [shift_zero] using ((shift_cont y v).continuousWithinAt
    (x:=0) (s:=Ioi 0)).tendsto

theorem JordanDisk.outward (p : JordanDisk f) (hx : x ∈ rim)
    (hd : d ≠ 0) (w : HasDerivWithinAt f d inside x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), shift (f x) (d*x) t ∉ filled f := by
  let G := inverseTrace f inside
  let v := d*x
  have a : v ≠ 0 := mul_ne_zero hd (unit_ne hx)
  have m : G (f x) = x := inverse_at p.inj (rim_in hx)
  have q := inverse_deriv compact_inside p.cont p.inj (rim_in hx) w hd
  have c : Continuous (fun z : ℂ => (z*v/x).re) := by fun_prop
  have b : 0 < (d⁻¹*v/x).re := by
    rw [show d⁻¹*v/x = 1 by unfold v; rw [inv_mul_cancel_left₀ hd,div_self (unit_ne hx)]]
    simp
  have s := ((c.tendsto _).comp (hasDerivWithinAt_iff_tendsto_slope.mp q)).eventually
    (lt_mem_nhds b)
  filter_upwards [self_mem_nhdsWithin,(shift_at (f x) v).eventually
    (eventually_nhdsWithin_iff.mp s)] with t ht h
  intro u
  have t₀ : 0 < t := ht
  have k := Complex.ofReal_ne_zero.mpr t₀.ne'
  let y := shift (f x) v t
  have e : y - f x = (t:ℂ)*v := by simp [y,shift]
  have n : y ≠ f x := sub_ne_zero.mp (e.trans_ne (mul_ne_zero k a))
  have l : 0 < (slope G (f x) y * v / x).re := h ⟨u,n⟩
  have i : slope G (f x) y * v / x = (G y / x - 1) / (t:ℂ) := by
    rw [slope_def_field,m,e]
    have j := unit_ne hx
    field_simp
  have j : ‖G y / x‖ ≤ 1 := by
    rw [norm_div,show ‖x‖ = 1 from hx,div_one]
    exact inverse_maps p.inj u
  rw [i,Complex.div_ofReal_re,Complex.sub_re,Complex.one_re] at l
  exact (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((Complex.re_le_norm _).trans j)) t₀.le)) l

end Welding
end
end ANNS.ChapterIII.Dynamics
