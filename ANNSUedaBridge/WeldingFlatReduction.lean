module

public import ANNSUedaBridge.WeldingAutomaticJet

/-! # ANNS III.3.11. Pulling one-sided extensions back from finite-order straightening charts. -/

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

theorem Straightens.extend (p : Straightens f F L x d) (q : JordanDisk f)
    (c : ContDiffAt ℝ (n+1:ℕ) G 0) (e : G =ᶠ[𝓝[upperSide] 0] h ∘ F) :
    ContDiffAt ℝ (n+1:ℕ) (G ∘ L) x ∧ G ∘ L =ᶠ[𝓝[(filled f)ᶜ] x] h := by
  constructor
  · apply ContDiffAt.comp _ _ (p.smooth.of_le (by simp))
    rwa [p.to_zero]
  filter_upwards [(p.upper_limit q).eventually e,mem_nhdsWithin_of_mem_nhds p.right]
    with y i j
  rw [comp_apply,i,comp_apply,j]

theorem JordanDisk.extends_of_arc (p : JordanDisk f) (m : x ∈ edge f)
    (v : ∀ (φ : ℝ → ℂ) (d : ℂ), BoundaryArc f x φ d → ∀ n : ℕ, ∃ N : ℕ, ∃ G : ℂ → ℂ,
      ContDiffAt ℝ (n+1:ℕ) G 0 ∧ G =ᶠ[𝓝[upperSide] 0] h ∘ arcJet φ (N+1)) :
    ExtendsFrom (filled f)ᶜ h x := by
  obtain ⟨φ,d,a⟩ := p.arc m
  intro n
  obtain ⟨N,G,c,e⟩ := v φ d a n
  obtain ⟨L,l⟩ := a.straightens N
  exact ⟨_,l.extend p c e⟩

theorem boundary_of_extends
    (v : ∀ f g h : ℂ → ℂ, JordanDisk f → f 0 = 0 →
      Biholomorphic g h ocean (filled f)ᶜ → Tendsto g (cocompact ℂ) (cocompact ℂ) →
      ∀ x ∈ edge f, ExtendsFrom (filled f)ᶜ h x) : BoundaryValues := by
  apply boundaryValues_of_inverse
  exact fun f g h p j q t x m => conformal_of_extends p q m (v f g h p j q t x m)

end Welding
end
end ANNS.ChapterIII.Dynamics
