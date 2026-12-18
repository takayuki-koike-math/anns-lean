module

public import Oka.NormalizeBoundedRestriction

/-! Limits of partially defined maps to the normalization, characterized by the weak coordinate values. -/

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

/-- A filter of branches with convergent weak coordinates has a limit
over its base limit, without assuming compactness of the source. -/
theorem branch_limit {F : Filter (Branch A)} [NeBot F] (h : Tendsto Branch.base F (𝓝 p))
    (t : ∀ f, Weak A p f → ∃ c, Tendsto (fun w => w.val f) F (𝓝 c)) :
    ∃ w : Branch A, w.base = p ∧ F ≤ 𝓝 w := by
  have := follow_neBot F
  obtain ⟨w,hw,e⟩ := branch_of_limits (follow_le h) (fun f hf => by
    obtain ⟨c,hc⟩ := t f hf
    exact ⟨c,follow_limit h hf hc⟩)
  subst p
  refine ⟨w,rfl,?_⟩
  suffices i : Tendsto id F (𝓝 w) by rwa [Tendsto,Filter.map_id] at i
  apply tends_to_branch h
  intro f hf
  obtain ⟨c,hc⟩ := t f hf
  exact (tendsto_nhds_unique (follow_limit h hf hc) (e f hf)) ▸ hc

/-- Points at which the map is already liftable by the inverse over
the normal locus. -/
def normalPart (A : Functions X) (j : TopCat.of Y ⟶ TopCat.of X) : Set Y :=
  j ⁻¹' (exceptional A)ᶜ

theorem normalPart_iff {j : TopCat.of Y ⟶ TopCat.of X} {q : Y} :
    q ∈ normalPart A j ↔ NormalAt A (j q) := not_not
end Oka.Grauert.Normalize
