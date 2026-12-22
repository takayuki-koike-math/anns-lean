module

public import ANNSUedaBridge.WeldingAngles

/-! # ANNS III.3.11. The angular derivative as a complex derivative of a trace. -/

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

open Complex (I)
variable {t : ℝ} {φ ψ : ℝ → ℂ}

theorem phase_punctured (hx : x ∈ rim) :
    Tendsto (phase x) (𝓝[rim \ {x}] x) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨(phase_limit hx).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz h
  have e := plot_phase hx hz.1
  rw [show phase x z = 0 from h,plot_zero] at e
  exact hz.2 e.symm

theorem slope_ratio (hx : x ∈ rim) (hz : z ∈ rim) :
    slope (f ∘ plot x) 0 (phase x z) / slope (plot x) 0 (phase x z) = slope f x z := by
  by_cases e : phase x z = 0
  · have q := plot_phase hx hz
    rw [e,plot_zero] at q
    rw [e,q]
    simp
  rw [slope_def_field]
  simp only [slope_def_module,sub_zero,comp_apply,plot_zero,plot_phase hx hz,Complex.real_smul,
    Complex.ofReal_inv]
  have t := Complex.ofReal_ne_zero.mpr e
  rw [mul_div_mul_left _ _ (inv_ne_zero t)]

theorem trace_deriv (hx : x ∈ rim) (h : HasDerivAt (f ∘ plot x) d 0) :
    HasDerivWithinAt f (d/(I*x)) rim x := by
  have p := (hasDerivAt_iff_tendsto_slope.mp h).div
    (hasDerivAt_iff_tendsto_slope.mp (plot_deriv x)) (mul_ne_zero Complex.I_ne_zero (unit_ne hx))
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (p.comp (phase_punctured hx)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact slope_ratio hx hz.1

end Welding
end
end ANNS.ChapterIII.Dynamics
