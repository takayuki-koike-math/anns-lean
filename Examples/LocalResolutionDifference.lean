import ANNS.ChapterIII.LocalResolutionDifference

section Example0
open CategoryTheory AlgebraicGeometry Set TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Reduction IdentityGluing IdentityGluing.OpenRestriction Modification LocalBlowups
open Monomial.Separation Parallel Crossings
set_option autoImplicit false
noncomputable section
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R T S L : LocRingSpC} {n m : ℕ}
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}

example (h : IsComplexSpace R) (w : AnalyticSubset R W)
    (hc : ∀ x ∈ W, IsCompact (connectedComponentIn W x)) : LocalBlowups.Split R W :=
  LocalBlowups.Split.of_components h w hc

example (a : DoubleOutside R W) (h : IsComplexSpace R) (hr : Reduced R) :
    SingleOff R (singular R) W :=
  a.single h hr

example (a : DoubleOutside R W) (h : IsComplexSpace R)
    (hr : Reduced R) (w : AnalyticSubset R W) (c : W ⊆ singular R)
    (hc : ∀ x ∈ W, IsCompact (connectedComponentIn W x)) :
    ∃ (Q : LocRingSpC) (f : Q ⟶ R), Smoothing f :=
  a.compact_components h hr w c hc

end
end Example0

section Example1
open CategoryTheory AlgebraicGeometry Set TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Reduction IdentityGluing IdentityGluing.OpenRestriction Modification LocalBlowups
open Monomial.Separation Parallel Crossings
set_option autoImplicit false
noncomputable section
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R T S L : LocRingSpC} {n m : ℕ}
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}

open NaturalTower NaturalTower.Sheets
variable {φ : ℂ → ℂ}

example (u : ∀ t, AnalyticAt ℂ φ t) :
    DoubleOutside (surface φ) (exceptional φ) :=
  surface_double u

example (u : ∀ t, AnalyticAt ℂ φ t) (e : φ 0 ≠ 0) :
    ∃ (Q : LocRingSpC) (f : Q ⟶ surface φ), Smoothing f :=
  surface_smoothing u e

example :
    ∃ R : LocRingSpC, IsComplexSpace R ∧ Reduced R ∧
      IsConnected (singular R) ∧ ¬ IsCompact (singular R) ∧
      (∃ (G : LocRingSpC) (π : G ⟶ R), Smoothing π) ∧
      ∀ (T : LocRingSpC) (ρ : T ⟶ R), IsComplexManifold T →
        ¬ Nonempty (Tower ρ (singular R)) :=
  strict_difference

example :
    ∃ (R G : LocRingSpC) (π : G ⟶ R), IsComplexManifold G ∧ Over π (singular R) ∧
      OnOpens π (singular R) ∧ ¬ Nonempty (Tower π (singular R)) :=
  locally_finite_not_tower

end
end Example1

section Example2
open CategoryTheory AlgebraicGeometry Set TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Reduction IdentityGluing IdentityGluing.OpenRestriction Modification LocalBlowups
open Monomial.Separation Parallel Crossings
set_option autoImplicit false
noncomputable section
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R T S L : LocRingSpC} {n m : ℕ}
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}

open NaturalTower NaturalTower.Sheets
variable {φ : ℂ → ℂ}
example (h : IsComplexSpace R) (s : Scattered R W) : AnalyticSubset R W :=
  analytic_scattered h s

example (a : DoubleOutside R W) (h : IsComplexSpace R)
    (hr : Reduced R) (s : Scattered R W) (c : W ⊆ singular R) :
    ∃ (Q : LocRingSpC) (f : Q ⟶ R), Smoothing f :=
  a.scattered h hr s c

example (u : ∀ t, AnalyticAt ℂ φ t) (e : φ 0 ≠ 0) :
    Scattered (surface φ) (exceptional φ) :=
  exceptional_scattered u e

example (u : ∀ t, AnalyticAt ℂ φ t) (e : φ 0 ≠ 0)
    (a : DoubleOutside (surface φ) (exceptional φ)) :
    ∃ (Q : LocRingSpC) (f : Q ⟶ surface φ), Smoothing f :=
  a.thin u (exceptional_thin u e)

end
end Example2

section Example3
open CategoryTheory AlgebraicGeometry Set TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Reduction IdentityGluing IdentityGluing.OpenRestriction Modification LocalBlowups
open Monomial.Separation Parallel Crossings
set_option autoImplicit false
noncomputable section
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R T S L : LocRingSpC} {n m : ℕ}
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}

example [LocallyRingedSpace.IsOpenImmersion i.val]
    (D : Square i ρ π) (a : Over π W) (c : W ⊆ range i.val.base) :
    Nonempty (Tower π W) ↔ Nonempty (Tower ρ (i.val.base ⁻¹' W)) :=
  tower_across_iff D a c

example (a : LocalBlowups.Split R W) (b : ModificationByCenters π W) :
    Nonempty (Tower π W) :=
  a.tower b

example (h : Over π W) (k : ∀ x ∈ W, IsCompact (connectedComponentIn W x)) :
    Nonempty (Tower π W) ↔ OnOpens π W :=
  tower_iff_compact_components h k

example (a : Smoothing π) (v : ¬ Nonempty (Tower π (singular R))) :
    ∃ x ∈ singular R, ¬ IsCompact (connectedComponentIn (singular R) x) :=
  a.noncompact_component v

end
end Example3
