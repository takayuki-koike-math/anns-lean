module

public import Oka.ConstructibleFunctions

/-! Generic constancy of compactly finite functions with constructible level sets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Constructible
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 210000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}

theorem Stratified.generic (s : Stratified X H) (a : AnalyticSubset X.A E)
    (r : Irreducible X.A E) :
    ∃ (b : α) (F : Set X), AnalyticSubset X.A F ∧ F ⊂ E ∧ closure (E \ F) = E ∧
      ∀ x ∈ E \ F, H x = b := by
  obtain ⟨x,hx⟩ := r.1
  obtain ⟨L,c,u⟩ := exists_compact_mem_nhds x
  let A := fun b => closure (E ∩ {z | H z = b})
  have t := (s.finite c).image A
  have l : ∀ Z ∈ A '' (H '' L), AnalyticSubset X.A Z := by
    rintro _ ⟨b,_,rfl⟩
    exact ((analytic a).inter (s.level b)).closure
  have j : E ⊆ ⋃₀ (A '' (H '' L)) := by
    apply r.identity X.atlas a (AnalyticSets.finite_union t l) hx
    filter_upwards [u] with y hy v
    exact ⟨_,⟨H y,⟨y,hy,rfl⟩,rfl⟩,_root_.subset_closure ⟨v,rfl⟩⟩
  obtain ⟨_,⟨b,_,rfl⟩,i⟩ := r.finite t l j
  obtain ⟨F,g,h,e,k⟩ := dense_open (s.level b) a r i
  exact ⟨b,F,g,h,e,fun _ z => k z⟩
end Oka.Grauert.AnalyticSpace.Constructible
