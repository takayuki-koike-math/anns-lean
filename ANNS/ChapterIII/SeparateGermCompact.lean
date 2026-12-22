module

public import ANNS.ChapterIII.SeparateGermFinite

/-! # ANNS III.2.71–72. Pointwise criterion near a compact set meeting only isolated centers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated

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
variable {I : DefiningIdeal R}
open LocalEquation
open Reduction
variable {α : Type} {F : Finset α} {P : α → Set R.space} {r : α → ℕ}
    {snc inv : Prop}
open OpenRestriction
variable {x : R.space} {K : Set R.space}

theorem solve_near (a : Base I) (hc : IsCompact K) (d : IsolatedAlong I.support K)
    (f : ∀ x ∈ K ∩ I.support, NearPoint I x snc inv) :
    ∃ U : Opens R.space, K ⊆ U ∧ (U : Set R.space) ∩ I.support = K ∩ I.support ∧
      ∃ n, Solved (Resolution.restrict I U) n snc inv := by
  have hw := analytic_closed a.analytic
  have hf := finite_along hw hc d
  obtain ⟨U,hu,e⟩ := exact_neighborhood hw d
  have b := restrict_bij U I
  rw [e] at b
  have hs : (Resolution.restrict I U).support.Finite :=
    (hf.preimage (embedding (inclusion R U)).injective.injOn).subset b.mapsTo
  refine ⟨U,hu,e,(finite_iff (a.pull (inclusion R U)) hs).mpr ?_⟩
  intro y hy
  exact (f _ (b.mapsTo hy)).pull (inclusion R U) (y := y)

theorem near_iff (a : Base I) (hc : IsCompact K) (d : IsolatedAlong I.support K) :
    (∃ U : Opens R.space, K ⊆ U ∧ ∃ n, Solved (Resolution.restrict I U) n snc inv) ↔
      ∀ x ∈ K ∩ I.support, NearPoint I x snc inv := by
  constructor
  · rintro ⟨U,hu,t⟩ x hx
    exact ⟨_,inclusion R U,inferInstance,⟨⟨x,hu hx.1⟩,rfl⟩,t⟩
  intro f
  obtain ⟨U,hu,_,t⟩ := solve_near a hc d f
  exact ⟨U,hu,t⟩

theorem local_log_iff (a : Base I) (hc : IsCompact K) (d : IsolatedAlong I.support K) :
    (∃ U : Opens R.space, K ⊆ U ∧ Near I U) ↔
      ∀ x ∈ K ∩ I.support, ∃ (L : LocRingSpC) (b : L ⟶ R),
        LocallyRingedSpace.IsOpenImmersion b.val ∧ x ∈ range b.val.base ∧
          ∃ (S : LocRingSpC) (σ : S ⟶ L), LogResolution (extendIdeal b I) σ := by
  constructor
  · rintro ⟨U,hu,t⟩ x hx
    exact ⟨_,inclusion R U,inferInstance,⟨⟨x,hu hx.1⟩,rfl⟩,t⟩
  intro f
  have g : ∀ x ∈ K ∩ I.support, NearPoint I x True True := by
    intro x hx
    obtain ⟨L,b,hb,hx',S,σ,k⟩ := f x hx
    exact ⟨L,b,hb,hx',Solved.of_log k⟩
  obtain ⟨U,hu,_,_,s⟩ := solve_near a hc d g
  obtain ⟨S,σ,_,k⟩ := Solved.log (a.pull (inclusion R U)) s
  exact ⟨U,hu,S,σ,k⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
