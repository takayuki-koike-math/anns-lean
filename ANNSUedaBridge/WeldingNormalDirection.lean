module

public import ANNSUedaBridge.WeldingStraighten

/-! # ANNS III.3.11. Identifying the correct side by the first variation on a normal ray. -/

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
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

theorem shift_deriv (x a : ℂ) : HasDerivAt (shift x a) a 0 := by
  have b := (Complex.ofRealCLM.hasDerivAt (x:=0)).mul_const a
  simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using! b.const_add x

theorem Straightens.tendsto (p : Straightens f F L x d) : Tendsto L (𝓝 x) (𝓝 0) := by
  simpa only [p.to_zero] using p.smooth.continuousAt.tendsto

theorem Straightens.forward (p : Straightens f F L x d) : Tendsto F (𝓝 0) (𝓝 x) := by
  simpa only [p.zero] using p.deriv.continuousAt.tendsto

theorem Straightens.line_iff (p : Straightens f F L x d) :
    ∀ᶠ z in 𝓝 0, F z ∈ edge f ↔ z.im = 0 := by
  filter_upwards [p.left,p.forward.eventually (eventually_nhdsWithin_iff.mp p.line)] with z hz h
  constructor
  · exact fun e => by simpa only [hz] using h e
  intro e
  have i : (z.re : ℂ) = z := by simpa [e] using z.re_add_im
  rw [← i]; exact p.real z.re

theorem Straightens.positive (p : Straightens f F L x d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < (L (shift x (I*d) t)).im := by
  have u : HasDerivAt L d⁻¹ (shift x (I*d) 0) := by rw [shift_zero];exact p.inverse
  let γ : ℝ → ℝ := Complex.im ∘ L ∘ shift x (I*d)
  have w : HasDerivAt γ 1 0 := by
    have b := u.scomp (0:ℝ) (shift_deriv x (I*d))
    rw [smul_eq_mul,mul_assoc,mul_inv_cancel₀ p.hd,mul_one] at b
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) b
  have v := (hasDerivWithinAt_iff_tendsto_slope.mp
    (w.hasDerivWithinAt (s:=Ioi 0))).eventually (lt_mem_nhds zero_lt_one)
  have h : Ioi (0:ℝ) \ {(0:ℝ)} = Ioi (0:ℝ) :=
    sdiff_eq_left.mpr (disjoint_singleton_right.mpr (lt_irrefl _))
  rw [h] at v
  filter_upwards [self_mem_nhdsWithin,v] with t ht i
  rw [slope_def_field,show γ 0 = 0 by simp [γ,p.to_zero],sub_zero,sub_zero] at i
  exact (div_pos_iff_of_pos_right ht).mp i

end Welding
end
end ANNS.ChapterIII.Dynamics
