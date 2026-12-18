module

public import Oka.ConstructibleReducedTest

/-! Constructibility follows from agreement with a constructible model on a nonempty analytic open part of every reduced irreducible closed subspace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Constructible
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 285000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}

theorem of_agreement (h : ∀ (Z : AnalyticSpace) (i : Z ⟶ X), ClosedImmersion i →
    Irreducible Z.A univ → (∀ z : Z, IsReduced (Z.LocalRing z)) →
    ∃ (v : Z → α) (F : Set Z), Stratified Z v ∧ AnalyticSubset Z.A F ∧
      Fᶜ.Nonempty ∧ ∀ z ∉ F, H (i.base z) = v z) : Stratified X H := by
  apply of_reduced
  intro Z i c r b
  obtain ⟨v,F,s,t,⟨y,l⟩,u⟩ := h Z i c r b
  obtain ⟨a,G,g,j,w⟩ := stratified_iff.mp s _ (analytic_univ _) r
  refine ⟨a,F ∪ G,AnalyticSets.union t g,?_,fun z d =>
    (u z (fun k => d (Or.inl k))).trans (w z ⟨trivial,fun k => d (Or.inr k)⟩)⟩
  by_contra k
  have e : univ ⊆ F ∪ G := fun z _ => Classical.byContradiction fun i => k ⟨z,i⟩
  exact (r.2 _ _ t g e).elim (fun d => l (d trivial)) j.2

theorem Stratified.combine {γ : Type} (s : Stratified X H) (t : Stratified X G)
    (v : α → β → γ) : Stratified X (fun x => v (H x) (G x)) :=
  (s.pair t).map (fun p => v p.1 p.2)
end Oka.Grauert.AnalyticSpace.Constructible
