module

public import ANNS.ChapterIII.LocalBlowOrdered

/-! # ANNS III.2.71–72. Local finiteness of the same ordered stages on every relatively compact open -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1190000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
open ANNS.ChapterIII.Coherence
open StrictBlowup RegularCenter

attribute [local instance] Parallel.Family.open_enter
variable {F : Parallel.Family ι R}
variable {H : Parallel.Family ι G}

/-- Pullback of a relatively compact open under a proper map. -/
theorem compact_preOpen (p : IsProperMap π.val.base)
    (c : IsCompact (closure (U : Set R.space))) :
    IsCompact (closure (π.val.base ⁻¹' (U : Set R.space))) := by
  apply (p.isCompact_preimage c).of_isClosed_subset isClosed_closure
  exact closure_minimal (preimage_mono subset_closure)
    (isClosed_closure.preimage π.val.base.hom.continuous)

/-- Tag the non-isomorphic stages by the sequence in which they occur. -/
def active (t : Tower π W) (s : Tower ψ (π.val.base ⁻¹' W))
    (U : Opens R.space) : Set (ℕ ⊕ ℕ) :=
  Sum.inl '' {n : ℕ | ¬ IsoOver (t.edge n) (preOpen (t.initial n) U)} ∪
  Sum.inr '' {n : ℕ | ¬ IsoOver (s.edge n) (preOpen (s.initial n) (preOpen π U))}

theorem active_finite (t : Tower π W) (s : Tower ψ (π.val.base ⁻¹' W))
    (p : IsProperMap π.val.base) (c : IsCompact (closure (U : Set R.space))) :
    (active t s U).Finite :=
  ((t.locally_finite c).image _).union ((s.locally_finite (U := preOpen π U) (compact_preOpen p c)).image _)

/-- A finite number of non-isomorphic stages over each relatively compact
open, for the same fixed global order and the same final map. -/
theorem TwoTowers.finite (a : TwoTowers π W)
    (w : AnalyticSubset R W) (d : Dense Wᶜ) :
    ∃ (T : LocRingSpC) (i : T ⟶ R) (ρ : G ⟶ T)
      (t : Tower i W) (s : Tower ρ (i.val.base ⁻¹' W)),
      ρ ≫ i = π ∧ ∀ U : Opens R.space, IsCompact (closure (U : Set R.space)) →
        (active t s U).Finite := by
  obtain ⟨T,i,ρ,e,⟨t⟩,⟨s⟩⟩ := a
  exact ⟨T,i,ρ,t,s,e,fun _ c => active_finite t s (t.modification w d).proper c⟩

theorem TwoTowers.complete (a : TwoTowers π (singular R))
    (h : IsComplexSpace R) (r : Reduced R) (g : IsComplexManifold G) :
    Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧ OnOpens π (singular R) ∧
    ∃ (T : LocRingSpC) (i : T ⟶ R) (ρ : G ⟶ T)
      (t : Tower i (singular R)) (s : Tower ρ (i.val.base ⁻¹' singular R)),
      ρ ≫ i = π ∧ ∀ U : Opens R.space, IsCompact (closure (U : Set R.space)) →
        (active t s U).Finite := by
  have b := a.smoothing h r g
  exact ⟨b.modification,iso_regular b.modification,b.factored.on_opens,
    a.finite b.modification.analytic b.modification.downstairs⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
