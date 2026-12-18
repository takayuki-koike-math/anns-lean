module

public import Oka.AnalyticChartPresentation

/-! Algebra operations preserve the local section condition on stalk families. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {x : X} {I : Type} {a b : ∀ t, stalk R t}

theorem SectionAt.add (h : SectionAt R x a) (k : SectionAt R x b) :
    SectionAt R x (fun t => a t + b t) := by
  obtain ⟨U,hU,s,hs⟩ := h
  obtain ⟨W,hW,r,hr⟩ := k
  refine ⟨U ⊓ W,⟨hU,hW⟩,ρ R inf_le_left s + ρ R inf_le_right r,fun y hy => ?_⟩
  rw [map_add,StalkRing.restrict,StalkRing.restrict,hs,hr]

theorem SectionAt.mul (h : SectionAt R x a) (k : SectionAt R x b) :
    SectionAt R x (fun t => a t * b t) := by
  obtain ⟨U,hU,s,hs⟩ := h
  obtain ⟨W,hW,r,hr⟩ := k
  refine ⟨U ⊓ W,⟨hU,hW⟩,ρ R inf_le_left s * ρ R inf_le_right r,fun y hy => ?_⟩
  rw [map_mul,StalkRing.restrict,StalkRing.restrict,hs,hr]

theorem SectionAt.sum {c : I → ∀ t, stalk R t} (h : ∀ i, SectionAt R x (c i)) (s : Finset I) :
    SectionAt R x (fun t => ∑ i ∈ s, c i t) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⊤,trivial,0,fun y hy => by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Oka.Grauert.AnalyticChart
