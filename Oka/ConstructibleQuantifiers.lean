module

public import Oka.ConstructibleFibre

/-! Elimination of fibre quantifiers over a constructible part of a proper analytic support. -/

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
variable {α β : Type} {H : X → α}

theorem Stratified.preimage (f : X ⟶ Y) {G : Y → β} (l : Stratified Y G) :
    Stratified X (G ∘ f.base) := by
  refine ⟨fun {K} c => ?_,fun b => (l.level b).preimage f⟩
  rw [Set.image_comp]
  exact l.finite (c.image f.base.hom.continuous)

theorem Stratified.some (s : Stratified X H) {G : Y → β} (l : Stratified Y G)
    (w : OnCompacts X S) (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) (i : S ⊆ E) (P : α → β → Prop) :
    OnCompacts Y {y | ∃ x ∈ S, f.base x = y ∧ P (H x) (G y)} := by
  have v := ((s.collect w a h i).pair l).test (fun b => ∃ z ∈ b.1, P z b.2)
  intro D c
  apply (v c).congr
  intro y _
  exact ⟨fun ⟨_,⟨x,⟨t,e⟩,rfl⟩,u⟩ => ⟨x,t,e,u⟩,
    fun ⟨x,t,e,u⟩ => ⟨_,⟨x,⟨t,e⟩,rfl⟩,u⟩⟩

theorem Stratified.all (s : Stratified X H) {G : Y → β} (l : Stratified Y G)
    (w : OnCompacts X S) (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) (i : S ⊆ E) (P : α → β → Prop) :
    OnCompacts Y {y | ∀ x ∈ S, f.base x = y → P (H x) (G y)} := by
  simpa only [Set.compl_ofPred,not_exists,not_and,not_not] using
    (s.some l w a h i (fun b d => ¬ P b d)).compl
end Oka.Grauert.AnalyticSpace.Constructible
