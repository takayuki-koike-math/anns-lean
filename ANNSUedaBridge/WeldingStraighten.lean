module

public import ANNSUedaBridge.WeldingArcData

/-! # ANNS III.3.11. Smooth local straightening with a prescribed complex jet. -/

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

structure Straightens (f F L : ℂ → ℂ) (x d : ℂ) : Prop where
  hd : d ≠ 0
  jet : ContDiff ℝ ∞ F
  zero : F 0 = x
  to_zero : L x = 0
  deriv : HasDerivAt F d 0
  inverse : HasDerivAt L d⁻¹ x
  smooth : ContDiffAt ℝ ∞ L x
  left : ∀ᶠ z in 𝓝 0, L (F z) = z
  right : ∀ᶠ y in 𝓝 x, F (L y) = y
  real : ∀ t : ℝ, F t ∈ edge f
  line : ∀ᶠ y in 𝓝[edge f] x, (L y).im = 0
  ray : ∀ᶠ t in 𝓝[>] (0:ℝ), shift x (I*d) t ∉ filled f

theorem BoundaryArc.straightens (a : BoundaryArc f x φ d) (n : ℕ) :
    ∃ L, Straightens f (arcJet φ (n+1)) L x d := by
  have s := arcJet_smooth a.smooth (n+1)
  obtain ⟨e,j⟩ := a.jet_at n
  obtain ⟨L,c,b,w,u⟩ := real_inverse s.contDiffAt j a.hd (by simp)
  rw [e] at c b u
  have i := HasDerivAt.of_local_left_inverse (f:=arcJet φ (n+1)) c.continuousAt (by rwa [b]) a.hd u
  refine ⟨L,a.hd,s,e,b,j,i,c,w,u,fun t => ?_,?_,a.directed⟩
  · rw [arcJet_real];exact a.curve t
  have r : ∀ᶠ (t : ℝ) in 𝓝 (0:ℝ), L (arcJet φ (n+1) t) = (t:ℂ) :=
    (show Tendsto Complex.ofReal (𝓝 0) (𝓝 0) by simpa using Complex.continuous_ofReal.tendsto 0).eventually w
  filter_upwards [a.near _ r] with y hy
  obtain ⟨t,ht,rfl⟩ := hy
  change L (arcJet φ (n+1) t) = (t:ℂ) at ht
  rw [arcJet_real] at ht
  rw [ht,Complex.ofReal_im]

end Welding
end
end ANNS.ChapterIII.Dynamics
