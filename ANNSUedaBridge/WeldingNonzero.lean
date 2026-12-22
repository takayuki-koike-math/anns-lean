module

public import ANNSUedaBridge.WeldingFlipRim

/-! # ANNS III.3.11. The complex derivative is necessarily nonzero at the boundary. -/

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

theorem edge_nonzero (p : JordanDisk f) (q : Biholomorphic g h ocean (filled f)ᶜ)
    (m : x ∈ edge f) (v : HasDerivAt F d x) (e : F =ᶠ[𝓝[(filled f)ᶜ] x] h) : d ≠ 0 := by
  intro u
  subst d
  obtain ⟨T,c,b,j⟩ := p.touching m
  have w := edge_image p q m v.continuousAt e
  have i : Tendsto T (𝓝[ball 0 1] 1) (𝓝[(filled f)ᶜ] x) := by
    rw [← b]
    exact (c.continuous.continuousWithinAt).tendsto_nhdsWithin j
  have z : F (T 1) ∈ rim := by rwa [b]
  apply schwarz_circle (P:=fun z => (h (T z))⁻¹) (F:=fun z => (F (T z))⁻¹)
  · intro y hy
    exact (((q.backward _ (j hy)).differentiableAt.comp _ (c _)).inv
      (ocean_ne (q.invMap (j hy)))).differentiableWithinAt
  · exact fun _ hy => inv_small (q.invMap (j hy))
  · change ‖(F (T 1))⁻¹‖ = 1
    rw [norm_inv,show ‖F (T 1)‖ = 1 from z,inv_one]
  · filter_upwards [i.eventually e] with y hy
    exact congrArg Inv.inv hy
  have l : HasDerivAt F 0 (T 1) := by rwa [b]
  simpa using! (l.comp (1:ℂ) (c 1).hasDerivAt).inv (unit_ne z)

end Welding
end
end ANNS.ChapterIII.Dynamics
