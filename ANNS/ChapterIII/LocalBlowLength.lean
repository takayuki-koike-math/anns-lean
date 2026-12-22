module

public import ANNS.ChapterIII.LocalBlowOpens

/-! # ANNS III.2.71–72. Length bound for a composition of two locally factored maps -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1263000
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

theorem Bound.enlarge (a : Bound π W K n) (c : W ⊆ Z) : Bound π Z K n := by
  intro T S i hi ρ D b
  obtain ⟨m,d,s⟩ := a D ((inter_subset_inter_right _ c).trans b)
  exact ⟨m,d,s.enlarge (preimage_mono c)⟩

theorem Factored.enlarge (a : Factored π W) (c : W ⊆ Z) : Factored π Z := by
  intro K k
  obtain ⟨n,v⟩ := a K k
  exact ⟨n,v.enlarge c⟩

theorem ModificationByCenters.enlarge (a : ModificationByCenters π W) (c : W ⊆ Z)
    (h : AnalyticSubset R Z) (hd : Dense Zᶜ) : ModificationByCenters π Z :=
  ⟨a.modification.enlarge h hd c,a.factored.enlarge c⟩

theorem change_source (a : Over π W) [LocallyRingedSpace.IsOpenImmersion i.val]
    (D : Square i ρ π) (E : Square i σ π)
    (s : Steps σ (i.val.base ⁻¹' W) n) : Steps ρ (i.val.base ⁻¹' W) n := by
  obtain ⟨e,_,h⟩ := compare_square D E
  have b := modification D a
  have c := modification E a
  have m := iso_over b.source c.source b.sourceReduced c.sourceReduced e
  rw [← h]
  exact s.comp (.iso m)

/-- The second bound is tested only over the inverse image of K. -/
theorem Bound.compose (a : Bound π W K n) (b : Bound ψ (π.val.base ⁻¹' W) (π.val.base ⁻¹' K) m)
    (p : Over (ψ ≫ π) W) : Bound (ψ ≫ π) W K (n+m) := by
  intro T S i hi ρ D c
  obtain ⟨L,f,⟨E⟩⟩ := inverse_image i π
  obtain ⟨Q,g,⟨F⟩⟩ := inverse_image E.lift ψ
  obtain ⟨u,d,s⟩ := a E c
  have w : range E.lift.val.base ∩ π.val.base ⁻¹' W ⊆ π.val.base ⁻¹' K := by
    rw [E.full,← preimage_inter]
    exact preimage_mono c
  obtain ⟨v,l,t⟩ := b F w
  rw [← E.compare_set] at t
  exact ⟨u+v,Nat.add_le_add d l,change_source p D (E.compose F) (s.comp t)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
