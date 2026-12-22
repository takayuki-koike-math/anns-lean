module

public import ANNS.ChapterIII.LocalBlowActive
public import ANNS.ChapterIII.LocalBlowDifference

/-! # ANNS III.2.71–72. A smoothing requiring a limit before subsequent centers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1390000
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
open Monomial Monomial.LocalCrossing Monomial.Depth
open ANNS.ChapterIII.ComplexTangent
open Atlas ChartModel LocalCoordinates
variable {c : T ⟶ S} {y : T.space}
variable {D : ι → Set R.space} {a : Finset ι}
variable {s : Finset (Fin n)} {f : H n → H n}
open NaturalTower NaturalTower.Sheets
variable {φ : ℂ → ℂ} {z : H 3} {p : (surface φ).space}

theorem surface_two (u : ∀ t, AnalyticAt ℂ φ t) (e : φ 0 ≠ 0) :
    ∃ (Q : LocRingSpC) (f : Q ⟶ surface φ),
      TwoTowers f (singular (surface φ)) ∧ IsComplexManifold Q :=
  (surface_double u).two (surface_complex u) (surface_reduced u)
    (exceptional_analytic u) inter_subset_left
    (Split.of_scattered (surface_complex u) (exceptional_scattered u e))

/-- This example separates one natural-number sequence from two, even
if the final smooth space and its map are left unspecified. -/
theorem two_not_one :
    ∃ R : LocRingSpC, IsComplexSpace R ∧ Reduced R ∧
      IsConnected (singular R) ∧ ¬ IsCompact (singular R) ∧
      (∃ (G : LocRingSpC) (π : G ⟶ R), TwoTowers π (singular R) ∧ IsComplexManifold G) ∧
      ∀ (T : LocRingSpC) (ρ : T ⟶ R), IsComplexManifold T →
        ¬ Nonempty (Tower ρ (singular R)) := by
  obtain ⟨φ,u,e,v⟩ := entire_exists
  exact ⟨surface φ,surface_complex u,surface_reduced u,singular_connected u,
    singular_noncompact u,surface_two u e,fun _ ρ => obstruction u e v ρ⟩

/-- The first limit is necessary. No finite sequence with smooth
centers over the singular locus can replace the first tower. -/
theorem essential_limit :
    ∃ (R G N : LocRingSpC) (π : G ⟶ R) (ψ : N ⟶ G)
      (t : Tower π (singular R)) (s : Tower ψ (π.val.base ⁻¹' singular R)),
      Smoothing (ψ ≫ π) ∧ IsoOver (ψ ≫ π) (smoothOpen R) ∧
      (∀ U : Opens R.space, IsCompact (closure (U : Set R.space)) → (active t s U).Finite) ∧
      (∀ n, ¬ Steps π (singular R) n) ∧
      ¬ Nonempty (Tower (ψ ≫ π) (singular R)) := by
  obtain ⟨R,h,r,_,_,⟨N,f,b,g⟩,no⟩ := two_not_one
  obtain ⟨_,j,_,G,π,ψ,t,s,e,l⟩ := b.complete h r g
  subst f
  have v := no _ (ψ ≫ π) g
  exact ⟨R,G,N,π,ψ,t,s,b.smoothing h r g,j,l,first_not_finite v s,v⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
