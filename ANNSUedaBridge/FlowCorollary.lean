module

public import ANNSUedaBridge.FlowStable

/-! # ANNS V.3.6. All four conditions for every elliptic suspension (309). -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open Metric Pseudoconvexity
namespace Data
variable (S : Data) {z w a : ℂ} {n m : ℕ} {U : Set S.Surface} {R L : ℝ}

/-- Even one locally pseudoconvex neighborhood inside the uniform window
chosen in ConvexSuspension suffices. -/
theorem linearizable_of_controlled (ho : Local (ℂ × ℂ) U)
    (hz : S.center ⊆ U) (hc : S.Controlled U) : S.germ.Linearizable := by
  by_cases hu : ‖S.μ‖ = 1
  · exact S.germ.linearizable_of_stable (S.stable_of_controlled hu ho hz hc) hu
  exact Koenigs.linearizable S.germ hu

theorem linearizable_iff_basis : S.germ.Linearizable ↔ S.PseudoconvexBasis := by
  refine ⟨S.basis_of_linearizable,fun h => ?_⟩
  obtain ⟨U,ho,hz,hc⟩ := h.controlled_neighborhood
  exact S.linearizable_of_controlled ho hz hc

/-- ANNS v1.2 Corollary V.3.6. For (iv) this proof uses the analytic continuation
principle of III §2.10 on (309), without invoking the general V.3.5. -/
theorem corollary_3_6 :
    (S.germ.Linearizable ↔ S.Semipositive) ∧ (S.Semipositive ↔ S.Tubular) ∧
      (S.Tubular ↔ S.PseudoconvexBasis) :=
  ⟨S.corollary_3_6_i_iii.1,S.corollary_3_6_i_iii.2,
    S.proposition_4_7_2.1.symm.trans S.linearizable_iff_basis⟩

theorem comparison_iff_basis :
    S.comparison.TrivialNear S.center ↔ S.PseudoconvexBasis :=
  S.proposition_4_7_2.2.symm.trans S.corollary_3_6.2.2

theorem non_linearizable_obstructions (h : ¬ S.germ.Linearizable) :
    ¬ S.Semipositive ∧ ¬ S.divisor.Near ∧ ¬ S.HasPole ∧ ¬ S.Tubular ∧
      ¬ S.comparison.TrivialNear S.center ∧ ¬ S.PseudoconvexBasis := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := S.non_linearizable h
  exact ⟨h₁,h₂,h₃,h₄,S.proposition_4_7_2.2.not.mp h₄,S.linearizable_iff_basis.not.mp h⟩

end Data

end
end ANNS.ChapterIV.Suspension
