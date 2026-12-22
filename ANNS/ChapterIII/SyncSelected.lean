module

public import ANNS.ChapterIII.SyncLabelComparison

/-! # ANNS III.2.71–72. Labels on centers over a smaller open -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R S T L P Q U V N O X Y G J : LocRingSpC} {n m k l d e : ℕ}
variable {π : T ⟶ R} {ρ : L ⟶ S} {φ : U ⟶ P} {ψ : V ⟶ Q}
variable {τ : N ⟶ T} {θ : O ⟶ L} {ξ : X ⟶ U} {η : Y ⟶ V}
variable {Z K : Set R.space} {W E : Set S.space} {F : Set P.space} {H : Set Q.space}
variable {r : Route π k} {s : Route ρ l} {t : Route φ d} {u : Route ψ m}
variable {a : Pairs R S} {b : Pairs P Q}
variable {A M C : FiniteIdeal R} {B H₁ D : FiniteIdeal S}
    {A₁ : FiniteIdeal T} {B₁ : FiniteIdeal L} {P₀ M₀ : FiniteIdeal P} {Q₀ N₀ : FiniteIdeal Q}
    {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ P} {g : G ⟶ Q}
    {i₁ : G ⟶ T} {j₁ : G ⟶ L} {f₁ : G ⟶ U} {g₁ : G ⟶ V}
    {i₂ : J ⟶ R} {j₂ : J ⟶ S} {f₂ : J ⟶ P} {g₂ : J ⟶ Q}
    {q : G ⟶ J} {j₃ : R ⟶ P} {j₄ : R ⟶ Q} {r₃ : T ⟶ U} {r₄ : T ⟶ V}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S} {x₀ : R.space}
variable {Γ : Comparisons R} {Δ : Comparisons S}
open LocalBlowups MinimalAmbient CompactPart
attribute [local instance] SharedOpen.lOpen SharedOpen.rOpen
variable {w : SharedOpen R S} {z : SharedOpen P Q}
    {r₁ : Route τ d} {s₁ : Route θ e} {t₁ : Route ξ k} {u₁ : Route η l}
variable {xs ys : List (ℚ × Event R)} {a₀ b₀ : Event R} {d₀ : ℚ}
    {D₀ : CompactExhaustion R.space} {atlas : ResolutionAtlas π}

namespace Event

theorem visible_mono (v : range i.val.base ⊆ range i₂.val.base) (a : visible i a₀) :
    visible i₂ a₀ := by
  obtain ⟨x,h⟩ := a
  obtain ⟨y,l⟩ := v ⟨x,rfl⟩
  exact ⟨y,show i₂.val.base y ∈ a₀.support from l.symm ▸ (show i.val.base x ∈ a₀.support from h)⟩

theorem support_on [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : Agrees (SharedOpen.diagonal i) a₀ b₀) {x : R.space} (h : x ∈ range i.val.base) :
    x ∈ a₀.support ↔ x ∈ b₀.support := by
  obtain ⟨y,rfl⟩ := h
  exact Set.ext_iff.mp a.support y

theorem visible_iff [LocallyRingedSpace.IsOpenImmersion i₂.val]
    (v : range i.val.base ⊆ range i₂.val.base) (a : Agrees (SharedOpen.diagonal i₂) a₀ b₀) :
    visible i a₀ ↔ visible i b₀ := by
  have h : i.val.base ⁻¹' a₀.support = i.val.base ⁻¹' b₀.support :=
    Set.ext fun x => support_on a (v ⟨x,rfl⟩)
  rw [visible,visible,h]

def selected (i : G ⟶ R) (xs : List (ℚ × Event R)) :=
  Labels.keep (fun a => decide (visible i a)) xs

theorem mem_selected : (d₀,a₀) ∈ selected i xs ↔ (d₀,a₀) ∈ xs ∧ visible i a₀ := by
  simp [selected,Labels.keep]

theorem map_selected (i : G ⟶ R) (xs : List (ℚ × Event R)) :
    (selected i xs).map Prod.snd = view i (xs.map Prod.snd) := Labels.map_keep _ _

theorem selected_twice (v : range i.val.base ⊆ range i₂.val.base) (xs : List (ℚ × Event R)) :
    selected i (selected i₂ xs) = selected i xs :=
  Labels.keep_keep (fun _ h => decide_eq_true (visible_mono v (of_decide_eq_true h))) _

/-- Comparison over an arbitrary common open follows from comparison of the
unlabelled histories and an equality of the two lists of retained labels. -/
theorem match_on [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : List.Forall₂ (Agrees (SharedOpen.diagonal i))
      (view i (xs.map Prod.snd)) (view i (ys.map Prod.snd)))
    (e : (selected i xs).map Prod.fst = (selected i ys).map Prod.fst) :
    List.Forall₂ (Labels.Aligned (Agrees (SharedOpen.diagonal i))) (selected i xs) (selected i ys) := by
  apply Labels.align e
  rw [map_selected,map_selected]
  exact h

theorem retained_times [LocallyRingedSpace.IsOpenImmersion i₂.val]
    (v : range i.val.base ⊆ range i₂.val.base)
    (h : List.Forall₂ (Labels.Aligned (Agrees (SharedOpen.diagonal i₂)))
      (selected i₂ xs) (selected i₂ ys)) :
    (selected i xs).map Prod.fst = (selected i ys).map Prod.fst := by
  have l := Labels.restrict h (p := fun a => decide (visible i a))
    (q := fun a => decide (visible i a))
    (fun a b g => by simp only [visible_iff v g])
  change List.Forall₂ _ (selected i (selected i₂ xs)) (selected i (selected i₂ ys)) at l
  rw [selected_twice v,selected_twice v] at l
  exact Labels.times l

end Event

/-- Labels on all occurrences, including centers outside the particular
compact set on which this history will be used. -/
structure Dated (s : List (Event R)) where
  list : List (ℚ × Event R)
  ordered : Labels.Ordered list
  forget : list.map Prod.snd = s

namespace Dated

theorem start (s : List (Event R)) : Nonempty (Dated s) := by
  obtain ⟨x,v,h⟩ := Labels.start s
  exact ⟨x,h,v⟩

theorem next [LocallyRingedSpace.IsOpenImmersion i.val]
    {s t : List (Event R)} (x : Dated s)
    (a : List.Forall₂ (Event.Agrees (SharedOpen.diagonal i)) (Event.view i s) (Event.view i t)) :
    ∃ y : Dated t, List.Forall₂ (Labels.Aligned (Event.Agrees (SharedOpen.diagonal i)))
      (Event.selected i x.list) (Event.selected i y.list) := by
  rw [← x.forget,← Event.map_selected] at a
  obtain ⟨y,u,g,e⟩ := Labels.extend (x.ordered.keep _) a
  exact ⟨⟨y,g,u⟩,e⟩

end Dated

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
