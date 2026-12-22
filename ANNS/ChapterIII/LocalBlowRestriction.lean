module

public import ANNS.ChapterIII.LocalBlowSquares

/-! # ANNS III.2.71–72. The restricted morphism itself has finite smooth-center factorizations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1066000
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

theorem ModificationByCenters.pull (a : ModificationByCenters π W)
    [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i ρ π) :
    ModificationByCenters ρ (i.val.base ⁻¹' W) :=
  ⟨OpenRestriction.modification D a.modification,a.factored.pull D⟩

theorem Smoothing.regular (a : Smoothing π) : IsoOver π (smoothOpen R) :=
  iso_regular a.modification

theorem Smoothing.pull (a : Smoothing π)
    [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i ρ π) : Smoothing ρ := by
  have b := a.toModificationByCenters.pull D
  rw [SingularLocus.preimage_open] at b
  exact ⟨b,manifold D.lift a.smooth⟩

theorem Desingularization.pull (a : Desingularization π)
    [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i ρ π) :
    Desingularization ρ := by
  have c := simple_square D a.normal
  rw [SingularLocus.preimage_open] at c
  exact ⟨a.toSmoothing.pull D,c⟩

theorem Desingularization.compact (a : Desingularization π) (k : IsCompact (singular R)) :
    FiniteResolution R := by
  obtain ⟨n,s⟩ := a.factored.compact k
  exact (Monomial.Separation.of_steps a.modification.target a.modification.targetReduced
    a.smooth s le_rfl a.normal).finite

theorem Smoothing.on_square (a : Smoothing π)
    [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i ρ π)
    (k : IsCompact (closure (range i.val.base))) : ∃ n, Steps ρ (singular T) n := by
  rw [← SingularLocus.preimage_open i]
  exact a.factored.on_square D k

theorem Desingularization.on_open (a : Desingularization π)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (k : IsCompact (closure (range i.val.base))) :
    ∃ (S : LocRingSpC) (ρ : S ⟶ T) (n : ℕ), Nonempty (Square i ρ π) ∧
      IsComplexManifold S ∧ Over ρ (singular T) ∧ IsoOver ρ (smoothOpen T) ∧
      Simple S (ρ.val.base ⁻¹' singular T) ∧ Steps ρ (singular T) n := by
  obtain ⟨S,ρ,⟨D⟩⟩ := inverse_image i π
  have b := a.pull D
  obtain ⟨n,s⟩ := a.toSmoothing.on_square D k
  exact ⟨S,ρ,n,⟨D⟩,b.smooth,b.modification,b.regular,b.normal,s⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
