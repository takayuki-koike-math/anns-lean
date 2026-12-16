module

public import Oka.FibreAnalytic

/-! Local analytic equations on finite intersections, including the empty intersection. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {p : Y}


theorem EquationsAt.univ (B : Functions Y) (p : Y) :
    EquationsAt B Set.univ p :=
  ⟨⊤,trivial,Empty,inferInstance,Empty.elim,fun _ => ⟨fun _ i => i.elim,fun _ => trivial⟩⟩

theorem EquationsAt.finite_inter {I : Type} [Fintype I] {G : I → Set Y}
    (h : ∀ i, EquationsAt B (G i) p) : EquationsAt B (⋂ i, G i) p := by
  suffices e : ∀ s : Finset I, EquationsAt B (⋂ i ∈ s, G i) p by simpa using e Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using univ B p
  | @insert i s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (h i).inter ih

end Oka.Grauert
