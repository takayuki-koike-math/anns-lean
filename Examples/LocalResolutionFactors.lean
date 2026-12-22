import ANNS.ChapterIII.LocalResolutionFactors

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

example (a : ModificationByCenters π W)
    (b : ModificationByCenters ψ (π.val.base ⁻¹' W)) :
    ModificationByCenters (ψ ≫ π) W := a.compose b

example (a : ModificationByCenters π (singular R)) (b : Smoothing ψ) :
    Smoothing (ψ ≫ π) := a.finish b

example (a : LocalBlowups.Bound π W K n)
    (b : LocalBlowups.Bound ψ (π.val.base ⁻¹' W) (π.val.base ⁻¹' K) m)
    (p : Over (ψ ≫ π) W) :
    LocalBlowups.Bound (ψ ≫ π) W K (n+m) := a.compose b p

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

example (t : Tower π W) : Factored π W := of_tower t

example (b : Resolved R) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Desingularization π :=
  of_resolved b

example (a : Smoothing π) [LocallyRingedSpace.IsOpenImmersion i.val]
    (D : IdentityGluing.Square i ρ π)
    (k : IsCompact (closure (range i.val.base))) : ∃ n, Steps ρ (singular T) n :=
  a.on_square D k

example (a : Desingularization π) [LocallyRingedSpace.IsOpenImmersion i.val]
    (D : IdentityGluing.Square i ρ π) : Desingularization ρ :=
  a.pull D

example (a : Desingularization π) (k : IsCompact (singular R)) :
    FiniteResolution R := a.compact k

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

attribute [local instance] LocalBlowups.Chart.opened
variable {C D E : LocalBlowups.Chart W} {F : ι → LocalBlowups.Chart W}

example (a : C.Included D) (b : D.Included E) :
    C.Included E := a.trans b

example (a : Compatible F) (h : IsComplexSpace R) (c : LocalBlowups.Covers F) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), IsComplexSpace G ∧ Reduced G ∧
      IsProperMap π.val.base ∧ Restricts π F := a.glue h c

example (a : Restricts π F) (c : LocalBlowups.Covers F) :
    Function.Surjective π.val.base := a.onto c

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

example (a : Over π W) (h : SmoothOff R W) :
    Factored π W ↔ OnOpens π W :=
  factored_iff a h

example (a : Over π W) (h : SmoothOff R W) :
    Factored π W ↔ ∀ K : Set R.space, IsCompact K → FiniteNear π W K :=
  near_iff a h

example : Smoothing π ↔ IsComplexManifold G ∧ Over π (singular R) ∧
    OnOpens π (singular R) := smoothing_iff

example (a : Over π W) (h : SmoothOff R W) [LocallyRingedSpace.IsOpenImmersion i.val]
    (D : IdentityGluing.Square i ρ π) (c : W ⊆ range i.val.base)
    (s : Steps ρ (i.val.base ⁻¹' W) n) : Steps π W n :=
  across D a h c s

end
end Example3

section Example4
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

attribute [local instance] LocalBlowups.Chart.opened
variable {F : ι → LocalBlowups.Chart (singular R)} [Nonempty ι]

example (a : Compatible F) (h : IsComplexSpace R) (hr : Reduced R) (c : LocalBlowups.Covers F)
    (b : ∀ j, Smoothing (F j).proj) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Smoothing π ∧ Restricts π F :=
  a.smoothing h hr c b

example (a : Compatible F) (h : IsComplexSpace R) (hr : Reduced R) (c : LocalBlowups.Covers F)
    (g : ∀ j, IsComplexManifold (F j).top)
    (s : ∀ j, ∃ n, Steps (F j).proj (singular (F j).base) n) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Smoothing π ∧ Restricts π F :=
  a.finite_smoothing h hr c g s

example (a : Compatible F) (c : LocalBlowups.Covers F) (k : IsCompact K) :
    ∃ j, K ⊆ (F j).region := a.compact c k

end
end Example4
