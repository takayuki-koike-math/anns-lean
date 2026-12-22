import ANNS.ChapterIII.LocalResolutionSNC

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

open StrictBlowup StrictBlowup.RegularCenter
open Marked (FiniteIdeal)
variable {M : FiniteIdeal R} {e : T ≅ M.ideal.object}

example {f : S ⟶ G} (a : Over π W) (b : Over ρ (i.val.base ⁻¹' W))
    (c : IsClosed (range f.val.base)) (e : f ≫ π = ρ ≫ i) :
    strict π W (range i.val.base) = range f.val.base :=
  strict_range a b c e

example (z : AnalyticSubset R Z) (s : SmoothOutside R Z W) :
    singular (vanishing R Z).object ⊆ (vanishing R Z).inclusionMap.val.base ⁻¹' W :=
  singular_inside z s

example (h : IsComplexSpace R) (r : Reduced R)
    (w : AnalyticSubset R W) (d : Dense Wᶜ) (k : IsCompact W)
    (z : AnalyticSubset R Z) (s : SmoothOutside R Z W) (b : Z ⊆ closure (Z \ W)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (n : ℕ),
      Steps π W n ∧ Resolution.Smooth G (strict π W Z) :=
  strict_compact h r w d k z s b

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

example (a : Over π W) : Factored π W ↔ OnOpens π W := factored_any_iff a

example [LocallyRingedSpace.IsOpenImmersion i.val] (D : IdentityGluing.Square i ρ π)
    (a : Over π W) (w : W ⊆ range i.val.base) :
    Factored π W ↔ Factored ρ (i.val.base ⁻¹' W) := across_iff D a w

example [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W)
    (c : W ⊆ range i.val.base) (b : ModificationByCenters ρ (i.val.base ⁻¹' W)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), ModificationByCenters π W ∧
      Nonempty (IdentityGluing.Square i ρ π) :=
  extend_local i h hr w c b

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
variable {F : ι → LocalBlowups.Chart (singular R)} [Nonempty ι]

example (a : Compatible F) (h : IsComplexSpace R) (hr : Reduced R) (c : LocalBlowups.Covers F)
    (b : ∀ j, Desingularization (F j).proj) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Desingularization π ∧ Restricts π F :=
  a.desingularization h hr c b

example (a : Compatible F) (h : IsComplexSpace R) (hr : Reduced R) (c : LocalBlowups.Covers F)
    (b : ∀ j, LogResolution (singularIdeal (F j).base) (F j).proj) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogModification (singularIdeal R) π ∧
      Desingularization π ∧ Restricts π F :=
  a.log_singular h hr c b

example (a : LogModification (singularIdeal R) π) : Desingularization π := a.resolve

example {I : DefiningIdeal R} (a : LogModification I π) (k : IsCompact I.support) :
    LogResolution I π := a.compact k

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

open StrictBlowup StrictBlowup.RegularCenter
open Marked (FiniteIdeal)
variable {M : FiniteIdeal R} {e : T ≅ M.ideal.object}

example (a : Resolution.Smooth T A) :
    Resolution.Smooth R ((includeMap e).val.base '' A) :=
  smooth_center e a

example (s : Stage ρ A) (b : Stage π ((includeMap e).val.base '' A)) :
    ∃ (D : FiniteIdeal G) (f : S ≅ D.ideal.object),
      includeMap f ≫ π = ρ ≫ includeMap e :=
  induced_stage e s b

example (s : Steps ρ A n)
    (h : IsComplexSpace R) (r : Reduced R) (w : AnalyticSubset R W) (d : Dense Wᶜ)
    (c : A ⊆ (includeMap e).val.base ⁻¹' W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (D : FiniteIdeal G) (f : S ≅ D.ideal.object),
      Steps π W n ∧ includeMap f ≫ π = ρ ≫ includeMap e :=
  lift_steps s e h r w d c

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

example (a : LocalBlowups.Split R W) (h : IsComplexSpace R)
    (p : IsProperMap π.val.base) : LocalBlowups.Split G (π.val.base ⁻¹' W) :=
  a.pull h p

example (a : LocalBlowups.Split R W)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W) (d : Dense Wᶜ)
    (z : AnalyticSubset R Z) (s : SmoothOutside R Z W) (b : Z ⊆ closure (Z \ W)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), ModificationByCenters π W ∧
      Resolution.Smooth G (strict π W Z) :=
  a.prepare h hr w d z s b

example (a : LocalBlowups.Split R W)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W) (d : Dense Wᶜ)
    (u : singular R ⊆ W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), ModificationByCenters π W ∧ IsComplexManifold G :=
  a.finish h hr w d u

end
end Example4

section Example5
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

example (a : LocalBlowups.Split R W)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W) (d : Dense Wᶜ)
    (z : AnalyticSubset R Z) (s : SmoothOutside R Z W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), ModificationByCenters π W ∧
      Resolution.Smooth G (strict π W Z) :=
  a.prepare_all h hr w d z s

example (u : SingleOff R Z W) (z : AnalyticSubset R Z)
    (p : Over π W) (s : Stage ψ (strict π W Z)) :
    singular N ⊆ (ψ ≫ π).val.base ⁻¹' W :=
  u.after z p s

example (u : SingleOff R (singular R) W)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W)
    (c : W ⊆ singular R) (a : LocalBlowups.Split R W)
    (s : SmoothOutside R (singular R) W) :
    ∃ (Q : LocRingSpC) (f : Q ⟶ R), Smoothing f :=
  u.smoothing h hr w c a s

end
end Example5
