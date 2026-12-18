module

public import Oka.NormalizeBranchLimit

/-! Pull weak germs back across the dense inverse image of the normal locus and extend their values. -/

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

def partialLift (a : Atlas A) (j : TopCat.of Y ⟶ TopCat.of X) (q : Y) :=
  lift a (j q)

def partialLiftValue (a : Atlas A) (j : TopCat.of Y ⟶ TopCat.of X) (f : X → ℂ) (q : Y) :=
  (partialLift a j q).val f

theorem partialLift_off (a : Atlas A) (u : Grauert.Map B A j) (h : Weak A (j q) f) :
    Off B (j ⁻¹' exceptional A) q (partialLiftValue a j f) := by
  obtain ⟨C,e⟩ := bounded_near h
  refine ⟨max C 0,le_max_right _ _,?_⟩
  filter_upwards [(j.hom.continuous.tendsto q).eventually (h.near.and e)] with y hy r
  have n := (normalPart_iff (A := A) (j := j) (q := y)).mp r
  exact ⟨pull_hol u (n.values a hy.1),
    (hy.2 _ (base_lift a (j y))).trans (le_max_left _ _)⟩

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

/-- A weak germ on the target pulled to the normal locus has a holomorphic
continuation near each normal point on the source. -/
theorem partialLift_extend (a : Atlas A) (c : Atlas B) (u : Grauert.Map B A j)
    (d : Dense (normalPart A j)) (n : NormalAt B q) (h : Weak A (j q) f) :
    ∃ g, Hol B q g ∧ g =ᶠ[𝓝[normalPart A j] q] partialLiftValue a j f :=
  n.extend c (analytic_preimage u (exceptional_analytic a)) d (partialLift_off a u h)
end Oka.Grauert.Normalize
