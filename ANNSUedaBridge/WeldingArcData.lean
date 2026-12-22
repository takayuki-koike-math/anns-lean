module

public import ANNSUedaBridge.WeldingOrientedArc

/-! # ANNS III.3.11. An arc with prescribed outward normal. -/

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

structure BoundaryArc (f : ℂ → ℂ) (x : ℂ) (φ : ℝ → ℂ) (d : ℂ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  base : φ 0 = x
  hd : d ≠ 0
  tangent : HasDerivAt φ d 0
  curve : ∀ t, φ t ∈ edge f
  near : ∀ T ∈ 𝓝 (0:ℝ), ∀ᶠ y in 𝓝[edge f] x, ∃ t ∈ T, φ t = y
  directed : ∀ᶠ t in 𝓝[>] (0:ℝ), shift x (I*d) t ∉ filled f

theorem JordanDisk.arc (p : JordanDisk f) (m : x ∈ edge f) :
    ∃ (φ : ℝ → ℂ) (d : ℂ), BoundaryArc f x φ d := by
  obtain ⟨y,hy,rfl⟩ := m
  have v : velocity f y ≠ 0 := p.loop.regular _ hy
  refine ⟨_,_,p.loop.smooth_arc hy,by simp [orientedArc],neg_ne_zero.mpr v,
    p.loop.arc_velocity hy,fun t => mem_image_of_mem _ (plot_mem hy _),
    fun _ a => p.loop.arc_near hy a,?_⟩
  have w := div_ne_zero v (mul_ne_zero Complex.I_ne_zero (unit_ne hy))
  have e := p.outward hy w (derivative_inside p.disc hy
    (trace_deriv hy ((p.loop.curve y hy).differentiableAt (by simp)).hasDerivAt))
  have i : velocity f y / (I*y) * y = I * -velocity f y := by
    have := unit_ne hy
    field_simp
    linear_combination Complex.I_sq
  rwa [i] at e

theorem BoundaryArc.jet_at (a : BoundaryArc f x φ d) (n : ℕ) :
    arcJet φ (n+1) 0 = x ∧ HasDerivAt (arcJet φ (n+1)) d 0 := by
  have j := arcJet_real φ (n+1) 0
  rw [Complex.ofReal_zero,a.base] at j
  have b := arcJet_deriv a.smooth n 0
  rw [Complex.ofReal_zero,a.tangent.deriv] at b
  exact ⟨j,b⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
