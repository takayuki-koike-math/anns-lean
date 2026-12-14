module

public import ANNS.ChapterI.UnboundedOperators
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! # Functional analysis of the elliptic estimate (I.8.29–31)

`V` is the strong domain norm, `H` the ambient norm, and `j` the inclusion.
The estimate and compactness of `j` are explicit hypotheses. Closedness of
the actual operator graph and finite-dimensionality of its kernel are proved.
No identification of these spaces with geometric Sobolev spaces is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology

namespace ANNS.EllipticEstimate

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The lower-order remainder in the a priori estimate is the actual inclusion. -/
def Estimate (j P : V →L[ℂ] H) (C : ℝ) : Prop :=
  ∀ v, ‖v‖ ≤ C * (‖P v‖+‖j v‖)

theorem graph_antilipschitz (j P : V →L[ℂ] H) {C : ℝ} (hC : 0 ≤ C)
    (hest : Estimate j P C) : AntilipschitzWith ⟨2*C,by positivity⟩ (j.prod P) := by
  apply ContinuousLinearMap.antilipschitz_of_bound
  intro v
  change ‖v‖ ≤ (2*C)*max ‖j v‖ ‖P v‖
  have h₁ := le_max_left ‖j v‖ ‖P v‖
  have h₂ := le_max_right ‖j v‖ ‖P v‖
  have h := hest v
  nlinarith

theorem graph_closed [CompleteSpace V] (j P : V →L[ℂ] H) {C : ℝ}
    (hC : 0 ≤ C) (hest : Estimate j P C) : IsClosed (Set.range (j.prod P)) :=
  (graph_antilipschitz j P hC hest).isClosed_range (j.prod P).uniformContinuous

/-- Realize an operator on the range of the inclusion in the ambient space. -/
def realization (j P : V →L[ℂ] H) : Operator.Map H H :=
  (j.prod P).range.toLinearPMap

theorem realization_graph (j P : V →L[ℂ] H) (hj : Injective j) :
    (realization j P).graph=(j.prod P).range := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨x,y⟩ ⟨v,hv⟩ hx
  have hjv : j v=0 := (congrArg Prod.fst hv).trans hx
  have hv0 : v=0 := hj (hjv.trans j.map_zero.symm)
  have hpv := congrArg Prod.snd hv
  simpa [hv0] using hpv.symm

theorem realization_closed [CompleteSpace V] (j P : V →L[ℂ] H) (hj : Injective j)
    {C : ℝ} (hC : 0 ≤ C) (hest : Estimate j P C) : (realization j P).IsClosed := by
  change IsClosed ((realization j P).graph : Set (H × H))
  rw [realization_graph j P hj]
  exact graph_closed j P hC hest

theorem finiteDimensional_of_compact_bound [CompleteSpace V] (j : V →L[ℂ] H)
    (hc : IsCompactOperator j) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ v, ‖v‖ ≤ C*‖j v‖) : FiniteDimensional ℂ V := by
  have ha : AntilipschitzWith ⟨C,hC⟩ j := j.antilipschitz_of_bound hb
  have he := ha.isClosedEmbedding j.uniformContinuous
  obtain ⟨K,hK,hsub⟩ := hc.image_closedBall_subset_compact (r := (1 : ℝ))
  have hball : IsCompact (Metric.closedBall (0 : V) 1) :=
    (he.isCompact_preimage hK).of_isClosed_subset Metric.isClosed_closedBall
      (fun v hv ↦ hsub ⟨v,hv,rfl⟩)
  apply FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ)
  exact (isCompactOperator_iff_image_closedBall_subset_compact
    (f := (LinearMap.id : V →ₗ[ℂ] V)) zero_lt_one).mpr
      ⟨Metric.closedBall 0 1,hball,by simp⟩

/-- Compact inclusion plus the elliptic estimate makes the kernel finite-dimensional. -/
theorem finiteDimensional_kernel [CompleteSpace V] (j P : V →L[ℂ] H)
    (hc : IsCompactOperator j) {C : ℝ} (hC : 0 ≤ C) (hest : Estimate j P C) :
    FiniteDimensional ℂ P.ker := by
  let : CompleteSpace P.ker := P.isClosed_ker.completeSpace_coe
  apply finiteDimensional_of_compact_bound (j.comp P.ker.subtypeL) (hc.comp_clm _) hC
  intro v
  change ‖v.val‖ ≤ C*‖j v.val‖
  simpa only [
    (show P v.val=0 from v.property),norm_zero,zero_add] using hest v.val

end ANNS.EllipticEstimate
