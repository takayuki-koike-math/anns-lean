import ANNS.ChapterIII.LocalResolutionSeries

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

open Monomial Monomial.LocalCrossing Monomial.Depth
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension Dimension
open scoped ENat

example (a : NCOff R W (n+1)) (p : Over π W)
    (s : Stage ψ (strict π W (iterSing R n))) :
    NCOff N ((ψ ≫ π).val.base ⁻¹' W) n :=
  a.drop p s

example (v : NCOff R W n) (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W)
    (c : W ⊆ singular R) (k : ∀ x ∈ W, IsCompact (connectedComponentIn W x)) :
    ResolvedIn R (singular R) n :=
  v.compact_components h hr w c k

example (h : IsComplexSpace R) (hr : Reduced R)
    (w : AnalyticSubset R W) (c : W ⊆ singular R)
    (k : ∀ x ∈ W, IsCompact (connectedComponentIn W x))
    (g : ∀ x ∈ singular R, x ∉ W → LocalPresentation R x)
    (d : ∀ x ∈ singular R, x ∉ W → localDim R x ≤ n) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Smoothing π :=
  (crossings_dimension h hr w c k g d).smoothing h hr

end
end Example0

section Example1
open CategoryTheory AlgebraicGeometry Set TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Reduction IdentityGluing IdentityGluing.OpenRestriction Modification LocalBlowups
open Monomial.Separation Crossings
set_option autoImplicit false
noncomputable section
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R T S L : LocRingSpC} {n m : ℕ}
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}

open Monomial Monomial.LocalCrossing Monomial.Depth

example (h : IsComplexSpace R) (n : ℕ) : AnalyticSubset R (iterSing R n) :=
  iterSing_analytic h n

example (g : NC R) (h : IsComplexSpace R) (v : 0 < n) :
    singularPart R (atLeast R n) = atLeast R (n+1) :=
  singular_at_depth g h v

example (h : IsComplexSpace R) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] (g : NC T) (n : ℕ) :
    i.val.base ⁻¹' iterSing R n = atLeast T (n+2) :=
  iterSing_on h i g n

example (g : NC R) (h : IsComplexSpace R) : singularPart R (singular R) = atLeast R 3 :=
  iterSing_eq g h 1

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

example (u : ∀ t, AnalyticAt ℂ φ t) (e : φ 0 ≠ 0) :
    ∃ (Q : LocRingSpC) (f : Q ⟶ surface φ),
      TwoTowers f (singular (surface φ)) ∧ IsComplexManifold Q :=
  surface_two u e

example (a : TwoTowers π (singular R)) (h : IsComplexSpace R)
    (r : Reduced R) (g : IsComplexManifold G) : Smoothing π :=
  a.smoothing h r g

example (a : TwoTowers π W) (w : AnalyticSubset R W) (d : Dense Wᶜ) :
    ∃ (T : LocRingSpC) (i : T ⟶ R) (ρ : G ⟶ T)
      (t : Tower i W) (s : Tower ρ (i.val.base ⁻¹' W)),
      ρ ≫ i = π ∧ ∀ U : Opens R.space, IsCompact (closure (U : Set R.space)) →
        (active t s U).Finite :=
  a.finite w d

example :
    ∃ R : LocRingSpC, IsComplexSpace R ∧ Reduced R ∧
      IsConnected (singular R) ∧ ¬ IsCompact (singular R) ∧
      (∃ (G : LocRingSpC) (π : G ⟶ R), TwoTowers π (singular R) ∧ IsComplexManifold G) ∧
      ∀ (T : LocRingSpC) (ρ : T ⟶ R), IsComplexManifold T →
        ¬ Nonempty (Tower ρ (singular R)) :=
  two_not_one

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

example : Nonempty (Series π W 0) ↔ Nonempty (Tower π W) :=
  series_zero

example : Nonempty (Series π W 1) ↔ TwoTowers π W :=
  series_one

example (a : Series π W m) (b : Series ψ (π.val.base ⁻¹' W) n) :
    Nonempty (Series (ψ ≫ π) W (n+1+m)) :=
  a.append b

example (a : Series π (singular R) n)
    (h : IsComplexSpace R) (r : Reduced R) (g : IsComplexManifold G) :
    Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧ OnOpens π (singular R) ∧
    ∀ U : Opens R.space, IsCompact (closure (U : Set R.space)) →
      (a.activeStages U).Finite :=
  a.complete h r g

end
end Example3

section CompactComponents
open CategoryTheory Set TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open IdentityGluing.Neighbourhoods Reduction Monomial.Separation

variable {R : LocRingSpC} (h : IsComplexSpace R) (hr : Reduced R)
    (hc : ∀ x ∈ singular R, IsCompact (connectedComponentIn (singular R) x))

include h hr in
example (K : Set R.space) (hk : IsCompact K) : SmoothNear R K :=
  finite_neighbourhood h hr hk

include h hr hc in
example : Parallel.Resolved R := resolve_compact_components h hr hc

include h hr hc in
example : ∃ (G : LocRingSpC) (π : G ⟶ R), LocalBlowups.Desingularization π :=
  desingularize_compact_components h hr hc

end CompactComponents
