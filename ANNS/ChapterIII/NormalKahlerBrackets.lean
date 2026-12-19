module

public import ANNS.ChapterIII.LefschetzLetters
public import ANNS.ChapterIII.NormalSymbolAction

/-! # ANNS III.2.106. The two first-order commutators at a normal centre, retaining the connection term -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open TopologicalSpace Filter Set
open WithFrame.Connection

variable {U V : Opens (H n)} {x : H n} {a : H n → Mat n}
    {P Q : Mat n → Module.End ℂ (Alg n)}


variable {g : BaseMetric U}
local notation "S₀" => Natural.star.localOp g
local notation "B₀" => Natural.down.localOp g

def phaseK : Side → ℂ
  | .hol => I
  | .anti => -I

theorem normal_dolbeault (h : (0 : H n) ∈ U) (hg : NormalCoordinates.NormalAtZero g.m)
    (s : Side) (u : Local U) :
    evaluate U 0 (B₀ (onForms U s u)) - evaluate U 0 (onForms U s (B₀ u)) =
      phaseK s • evaluate U 0 (S₀ (onForms U s (S₀ u))) := by
  rw [eval_lower h hg,eval_hodge h hg,delta_sum,delta_sum,delta_sum,
    map_sum,map_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have e₁ : delta U s i 0 (B₀ u) = Λ n (delta U s i 0 u) :=
    (delta_operator h hg smooth_lower s i u).trans (lower_one _)
  have e₂ : delta U s i 0 (S₀ u) = hodge n (delta U s i 0 u) :=
    (delta_operator h hg smooth_hodge s i u).trans (metricHodge_one _)
  rw [e₁,e₂]
  cases s
  · exact bracket_hol _ _
  · exact bracket_anti _ _

theorem normal_connection_term (h : (0 : H n) ∈ U) (hg : NormalCoordinates.NormalAtZero g.m)
    {a : Local U} (ha : a ∈ degree U 1 0) (u : Local U) :
    evaluate U 0 (B₀ (a*u)) - evaluate U 0 (a*(B₀ u)) =
      I • evaluate U 0 (S₀ (a * S₀ u)) := by
  rw [eval_lower h hg,eval_hodge h hg,wedge_eval,wedge_eval,wedge_eval,
    eval_lower h hg,eval_hodge h hg]
  exact bracket_one_form (evaluate_type ha h) _

end ANNS.ChapterIII.Bidegree.FiberHodge
