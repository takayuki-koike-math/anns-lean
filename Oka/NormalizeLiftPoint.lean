module

public import Oka.NormalizePartialLift

/-! Construct each point of the lifted map by its simultaneous coordinate limits. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem limit_exists (a : Atlas A) (c : Atlas B) (u : Grauert.Map B A j)
    (d : Dense (normalPart A j)) (n : NormalAt B q) :
    ∃ w : Branch A, w.base = j q ∧ Tendsto (partialLift a j) (𝓝[normalPart A j] q) (𝓝 w) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (d q)
  apply branch_limit (F := Filter.map (partialLift a j) (𝓝[normalPart A j] q))
  · rw [tendsto_map'_iff]
    simp only [Function.comp_def,partialLift,base_lift]
    exact
      (j.hom.continuous.continuousAt (x := q)).mono_left
        (nhdsWithin_le_nhds (s := normalPart A j))
  intro f hf
  obtain ⟨g,hg,e⟩ := partialLift_extend a c u d n hf
  exact ⟨g q,tendsto_map'_iff.mpr ((hg.continuousAt.mono_left nhdsWithin_le_nhds).congr' e)⟩

def liftPoint (a : Atlas A) (c : Atlas B) (u : Grauert.Map B A j)
    (d : Dense (normalPart A j)) (n : Normal B) (q : Y) :=
  (limit_exists a c u d (n q)).choose

theorem liftPoint_base (a : Atlas A) (c : Atlas B) (u : Grauert.Map B A j)
    (d : Dense (normalPart A j)) (n : Normal B) (q : Y) :
    (liftPoint a c u d n q).base = j q :=
  (limit_exists a c u d (n q)).choose_spec.1

theorem liftPoint_limit (a : Atlas A) (c : Atlas B) (u : Grauert.Map B A j)
    (d : Dense (normalPart A j)) (n : Normal B) (q : Y) :
    Tendsto (partialLift a j) (𝓝[normalPart A j] q) (𝓝 (liftPoint a c u d n q)) :=
  (limit_exists a c u d (n q)).choose_spec.2
end Oka.Grauert.Normalize
