module

public import ANNS.ChapterIII.LocalBlowRestriction
public import ANNS.ChapterIII.RelativeFunctor

/-! # ANNS III.2.71–72. Restriction in stages and extension of a factorization of a prescribed map -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1225000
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

/-- A previous choice of inverse image may be used as the inverse image
inside any larger open restriction. -/
theorem inside [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i ρ π)
    (E : Square b φ π) (e : j ≫ i = b) : Nonempty (Square j φ ρ) := by
  have s : range E.lift.val.base ⊆ range D.lift.val.base := by
    rw [D.full,E.full,← e]
    exact preimage_mono (by rintro _ ⟨x,rfl⟩; exact ⟨j.val.base x,rfl⟩)
  obtain ⟨v,hv,t⟩ := sub_open E.lift D.lift s
  have := OpenLift.mono i
  have p : v ≫ ρ = φ ≫ j := by
    apply (cancel_mono i).mp
    rw [Category.assoc,← D.comm,← Category.assoc,t,E.comm,Category.assoc,e]
  refine ⟨⟨v,hv,p,?_⟩⟩
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,(map_comp _ _ p y).symm⟩
  rintro ⟨y,hy⟩
  have z : π.val.base (D.lift.val.base x) ∈ range b.val.base := by
    rw [D.point,← hy]
    exact ⟨y,(map_comp _ _ e y).symm⟩
  obtain ⟨w,hw⟩ := E.above z
  exact ⟨w,(embedding D.lift).injective ((map_comp _ _ t w).trans hw)⟩

/-- Extend a finite factorization of the restriction of a prescribed
modification. The resulting factorization is of that same morphism. -/
theorem across [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i ρ π)
    (a : Over π W) (h : SmoothOff R W) (c : W ⊆ range i.val.base)
    (s : Steps ρ (i.val.base ⁻¹' W) n) : Steps π W n := by
  obtain ⟨L,f,t,⟨E⟩⟩ := extend_steps s i a.target a.targetReduced a.analytic
    a.downstairs c h Subset.rfl
  have g := t.over a.analytic a.downstairs
  let X : Extension i ρ W := ⟨G,π,a,D,c⟩
  let Y : Extension i ρ W := ⟨L,f,g,E,c⟩
  have b := iso_over a.source g.source a.sourceReduced g.sourceReduced (X.compare Y)
  have e : (X.compare Y).hom ≫ f = π := X.compare_proj Y
  rw [← e]
  exact t.comp (.iso b)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
