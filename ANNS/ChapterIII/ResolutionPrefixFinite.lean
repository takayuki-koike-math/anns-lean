module

public import ANNS.ChapterIII.ResolutionPrefixSingle

/-! # ANNS III.2.71–72. Embedding finite sequences in locally finite towers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Prefix

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings
open Reduction
variable {I : DefiningIdeal R}
open OpenRestriction.Levels Separated
variable {φ : T ⟶ R} {ψ : S ⟶ T}

def Stationary (u : Tower φ W) : Prop :=
  ∀ᶠ n in atTop, Over (u.tail n) ∅ ∧ Over (u.edge n) ∅

theorem stationary_prepend (t : Tower ψ (φ.val.base ⁻¹' W)) (d : Admissible φ W)
    (a : Stationary t) : Stationary (prepend t d) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 a
  apply eventually_atTop.2
  refine ⟨m+2,?_⟩
  intro n hn
  obtain ⟨l,rfl⟩ : ∃ l, n = l+2 := ⟨n-2,by omega⟩
  exact hm l (by omega)

theorem attach (s : Steps φ W n) :
    ∀ {S : LocRingSpC} {ψ : S ⟶ T} (t : Tower ψ (φ.val.base ⁻¹' W)),
      ∃ u : Tower (ψ ≫ φ) W, Stationary t → Stationary u := by
  induction s with
  | iso h =>
    intro S ψ t
    exact ⟨prepend t (Or.inl h),stationary_prepend t _⟩
  | single b hz =>
    intro S ψ t
    exact ⟨prepend t (Or.inr ⟨_,b,hz⟩),stationary_prepend t _⟩
  | comp _ _ ihf ihg =>
    intro L σ t
    obtain ⟨v,hv⟩ := ihg t
    obtain ⟨u,hu⟩ := ihf v
    rw [← Category.assoc]
    exact ⟨u,hu ∘ hv⟩

theorem source (a : Steps φ W n) : IsComplexSpace T ∧ Reduced T := by
  induction a with
  | iso h => exact ⟨h.source,h.sourceReduced⟩
  | single b _ => exact ⟨b.over.source,b.over.sourceReduced⟩
  | comp _ _ _ h => exact h

theorem of_steps (s : Steps φ W n) : ∃ u : Tower φ W, Stationary u := by
  obtain ⟨h,hr⟩ := source s
  let t := Tower.identity h hr (φ.val.base ⁻¹' W)
  obtain ⟨u,hu⟩ := attach s t
  have a : Stationary t := Eventually.of_forall (fun _ =>
    ⟨identity_over h hr,identity_over h hr⟩)
  have e : ∃ v : Tower (𝟙 T ≫ φ) W, Stationary v := ⟨u,hu a⟩
  rwa [Category.id_comp] at e

theorem finite_iff_stationary :
    (∃ n, Steps φ W n) ↔ ∃ t : Tower φ W, Stationary t := by
  constructor
  · rintro ⟨_,h⟩
    exact of_steps h
  rintro ⟨t,a⟩
  obtain ⟨_,ht,_⟩ := a.exists
  obtain ⟨m,_,s⟩ := steps_of_tail t ht
  exact ⟨m,s⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Prefix
