module

public import Oka.ConstructibleDense
public import Oka.PrincipalPartsOrder

/-! Numerical and set-valued functions with finite image and finite Boolean tests on compact subsets. -/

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

structure Stratified (X : AnalyticSpace) {α : Type} (H : X → α) : Prop where
  finite : ∀ {K : Set X}, IsCompact K → (H '' K).Finite
  level : ∀ b : α, OnCompacts X {x | H x = b}

theorem of_order [PartialOrder α] (a : PrincipalParts.AnalyticOrder (X := X) H) :
    Stratified X H := by
  refine ⟨a.finite,fun b => ?_⟩
  have p : Monotone (fun c : α => b ≤ c) := fun _ _ l t => le_trans t l
  have u := (analytic (a.increasing _ p)).diff (analytic (a.excess b))
  have e : {x | H x = b} = {x | b ≤ H x} \ {x | ¬ H x ≤ b} := by
    ext x
    simp only [mem_ofPred_eq,Set.mem_sdiff,not_not]
    exact ⟨fun h => ⟨h.ge,h.le⟩,fun h => le_antisymm h.2 h.1⟩
  exact e.symm ▸ u

theorem Stratified.test (s : Stratified X H) (P : α → Prop) :
    OnCompacts X {x | P (H x)} := by
  intro K c
  let F := {b ∈ H '' K | P b}
  let A := fun b => {x | H x = b}
  have t : On X (⋃₀ (A '' F)) K := by
    apply On.finite_union (((s.finite c).subset (show F ⊆ H '' K from fun _ h => h.1)).image A)
    rintro _ ⟨b,_,rfl⟩
    exact s.level b c
  apply t.congr
  intro x hx
  refine ⟨?_,fun p => ⟨_,⟨H x,⟨⟨x,hx,rfl⟩,p⟩,rfl⟩,rfl⟩⟩
  rintro ⟨_,⟨b,h,rfl⟩,e⟩
  change P (H x)
  rw [show H x = b from e]
  exact h.2

theorem Stratified.map (s : Stratified X H) (g : α → β) : Stratified X (g ∘ H) := by
  refine ⟨fun c => ?_,fun b => s.test (fun i => g i = b)⟩
  rw [Set.image_comp]
  exact (s.finite c).image g

theorem Stratified.pair (s : Stratified X H) (t : Stratified X G) :
    Stratified X (fun x => (H x,G x)) := by
  constructor
  · intro K c
    apply ((s.finite c).prod (t.finite c)).subset
    rintro _ ⟨x,h,rfl⟩
    exact ⟨⟨x,h,rfl⟩,⟨x,h,rfl⟩⟩
  intro b
  simpa only [Prod.ext_iff,Set.ofPred_and] using
    (s.level b.1).inter (t.level b.2)
end Oka.Grauert.AnalyticSpace.Constructible
