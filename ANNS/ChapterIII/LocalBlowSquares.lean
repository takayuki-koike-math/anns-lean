module

public import ANNS.ChapterIII.LocalBlowFactor

/-! # ANNS III.2.71–72. Nested open squares, compact exceptional loci and restriction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1050000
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

def identitySquare (π : G ⟶ R) : Square (𝟙 R) π π where
  lift := 𝟙 _
  immersion := iso_open (Iso.refl G)
  comm := by simp
  full := by
    ext z
    exact ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩

def nested [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i ρ π)
    (E : Square j φ ρ) : Square (j ≫ i) φ π where
  lift := E.lift ≫ D.lift
  immersion := comp_open _ _
  comm := by rw [Category.assoc,D.comm,← Category.assoc,E.comm,Category.assoc]
  full := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨φ.val.base x, (congrArg i.val.base (E.point x).symm).trans (D.point _).symm⟩
    rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := D.above (x := z) ⟨j.val.base x,hx⟩
    obtain ⟨p,rfl⟩ := E.above (x := y)
      ⟨x,(embedding i).injective (hx.trans (D.point y))⟩
    exact ⟨p,rfl⟩

theorem Bound.identity (a : Bound π W K n) (c : W ⊆ K) : ∃ m ≤ n, Steps π W m := by
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val := iso_open (Iso.refl R)
  exact a (identitySquare π) (inter_subset_right.trans c)

theorem Factored.compact (a : Factored π W) (k : IsCompact W) :
    ∃ n, Steps π W n := by
  obtain ⟨n,t⟩ := a W k
  obtain ⟨m,_,s⟩ := t.identity Subset.rfl
  exact ⟨m,s⟩

theorem Factored.on_square (a : Factored π W) [LocallyRingedSpace.IsOpenImmersion i.val]
    (D : Square i ρ π) (k : IsCompact (closure (range i.val.base))) :
    ∃ n, Steps ρ (i.val.base ⁻¹' W) n := by
  obtain ⟨n,t⟩ := a _ k
  obtain ⟨m,_,s⟩ := t D (inter_subset_left.trans subset_closure)
  exact ⟨m,s⟩

theorem Factored.pull (a : Factored π W) [LocallyRingedSpace.IsOpenImmersion i.val]
    (D : Square i ρ π) : Factored ρ (i.val.base ⁻¹' W) := by
  intro A hA
  obtain ⟨n,p⟩ := a _ (hA.image i.val.base.hom.continuous)
  refine ⟨n,?_⟩
  intro L Q j hj φ E e
  let _ := comp_open j i
  apply p (nested D E)
  rintro _ ⟨⟨x,rfl⟩,v⟩
  exact ⟨j.val.base x,e ⟨⟨x,rfl⟩,v⟩,rfl⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
