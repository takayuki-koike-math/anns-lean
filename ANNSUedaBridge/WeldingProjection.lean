module

public import ANNSUedaBridge.WeldingOutward

/-! # ANNS III.3.11. Locally injective real projection on the boundary. -/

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

open Complex (I)

def alongTangent (d z : ℂ) := (z/d).re

theorem Loop.projection (p : Loop f) (hx : x ∈ rim) :
    ∃ V ∈ 𝓝 (f x), InjOn (alongTangent (velocity f x)) (V ∩ edge f) := by
  let d := velocity f x
  let φ := f ∘ plot x
  have h : ContDiffAt ℝ ∞ φ 0 := p.curve x hx
  have a : HasDerivAt φ d 0 := (h.differentiableAt (by simp)).hasDerivAt
  have w : d ≠ 0 := p.regular _ hx
  have t : ContDiff ℝ ∞ (alongTangent d) :=
    Complex.reCLM.contDiff.comp (f:=fun z : ℂ => z/d) (contDiff_id.div_const _)
  have e : HasDerivAt (alongTangent d ∘ φ) 1 0 := by
    have i := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (a.div_const d)
    rw [div_self w] at i
    exact i
  obtain ⟨G,_,v⟩ := inverse_one (t.contDiffAt.comp _ h) e
  have j : ∀ᶠ z in 𝓝[rim] x, plot x (G (alongTangent d (f z))) = z := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((phase_limit hx).eventually v),
      self_mem_nhdsWithin] with z u hz
    change G (alongTangent d (f (plot x (phase x z)))) = phase x z at u
    rw [plot_phase hx hz] at u
    rw [u,plot_phase hx hz]
  have k := (inverse_cont rim_compact p.immersion.diff.continuousOn p.inj _
    (mem_image_of_mem f hx)).tendsto_nhdsWithin (inverse_maps p.inj)
  rw [inverse_at p.inj hx] at k
  have l : ∀ᶠ z in 𝓝[edge f] (f x), f (plot x (G (alongTangent d z))) = z := by
    filter_upwards [k.eventually j,self_mem_nhdsWithin] with z i hz
    rw [inverse_right p.inj hz] at i
    rw [i,inverse_right p.inj hz]
  let V := {z | z ∈ edge f → f (plot x (G (alongTangent d z))) = z}
  refine ⟨V,eventually_nhdsWithin_iff.mp l,?_⟩
  intro y hy z hz u
  exact (hy.1 hy.2).symm.trans ((congrArg (fun b => f (plot x (G b))) u).trans (hz.1 hz.2))

end Welding
end
end ANNS.ChapterIII.Dynamics
