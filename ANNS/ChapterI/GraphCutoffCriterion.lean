module

public import ANNS.ChapterI.GraphCutoffIdentity

/-! # I.8.63. Local regularity and cutoff estimates suffice to remove the defect. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.GraphCore

open Filter Topology WithLp
open scoped InnerProductSpace ComplexConjugate
variable {V W H K : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
namespace Pair
variable (P : Pair V W H K)

/-- For a compact cutoff a local test representative agrees with u after
multiplication, and against the cutoff tests and their Laplacians. -/
def Represents (χ : P.Cutoff) (M : H → H) (u : H) (z : V) : Prop :=
  P.j (χ.m z)=M u ∧ ‖P.j z‖ ≤ ‖u‖ ∧
    ∀ x,⟪P.j (χ.m x),P.j z⟫_ℂ=⟪P.j (χ.m x),u⟫_ℂ ∧
      ⟪P.j (P.b (P.a (χ.m x))),P.j z⟫_ℂ=⟪P.j (P.b (P.a (χ.m x))),u⟫_ℂ

theorem noDefect_of_cutoffs (χ : ℕ → P.Cutoff) (M : ℕ → H → H)
    (ht : ∀ u,Tendsto (fun n ↦ M n u) atTop (𝓝 u))
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) (hn : ∀ n,0 ≤ ε n)
    (hc : ∀ n x,‖(χ n).error x‖ ≤ ε n*‖P.j x‖)
    (hlocal : ∀ u,(∀ x,⟪P.j x+P.j (P.b (P.a x)),u⟫_ℂ=0) →
      ∀ n,∃ z,P.Represents (χ n) (M n) u z) :
    NoDefect P.j (fun x ↦ P.b (P.a x)) := by
  intro u hu
  have h (n : ℕ) : ‖M n u‖ ≤ ε n*‖u‖ := by
    obtain ⟨z,hz,hb,hc'⟩ := hlocal u hu n
    rw [← hz]
    refine ((χ n).bound z ?_).trans ((hc n z).trans (mul_le_mul_of_nonneg_left hb (hn n)))
    obtain ⟨h₁,h₂⟩ := hc' ((χ n).m z)
    rw [inner_add_left,h₁,h₂,← inner_add_left]
    exact hu _
  have h₀ := le_of_tendsto_of_tendsto' (ht u).norm (he.mul tendsto_const_nhds) h
  rw [zero_mul,norm_le_zero_iff] at h₀
  exact h₀
end Pair

end ANNS.GraphCore
