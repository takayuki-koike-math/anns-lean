module

public import ANNS.ChapterIII.LocalBlowSimple

/-! # ANNS III.2.71–72. Local finite log modifications and descent of the invertible ideal -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1240000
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
attribute [local instance] Chart.opened
variable {C D E : Chart W} {P₀ : ι → Chart W}

variable {I : DefiningIdeal R}

/-- The locally finite version of log resolution, for a prescribed morphism. -/
structure LogModification (I : DefiningIdeal R) (π : G ⟶ R) : Prop
    extends ModificationByCenters π I.support where
  smooth : IsComplexManifold G
  principal : Principalized I π

theorem LogModification.formula (a : LogModification I π) :
    ∃! D : Cartier.Divisor G, (∃ hD : Effective D, extendIdeal π I = Twist.ideal hD) ∧
      HasSNC (toWeil a.smooth D) :=
  (principalized_iff a.smooth).mp a.principal

theorem LogModification.resolve (a : LogModification (singularIdeal R) π) :
    Desingularization π := by
  have v := a.toModificationByCenters
  have b := a.principal.normal
  rw [singular_support a.modification.target] at v b
  exact ⟨⟨v,a.smooth⟩,b⟩

theorem LogModification.compact (a : LogModification I π) (k : IsCompact I.support) :
    LogResolution I π :=
  ⟨a.smooth,a.factored.compact k,a.modification,a.principal⟩

theorem from_log (a : LogResolution I π) : LogModification I π := by
  obtain ⟨n,s⟩ := a.steps
  exact ⟨.finite a.proper s,a.smooth,a.principal⟩

theorem LogModification.pull (a : LogModification I π)
    [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i ρ π) :
    LogModification (extendIdeal i I) ρ := by
  have h := a.toModificationByCenters.pull D
  rw [← extend_support] at h
  exact ⟨h,manifold D.lift a.smooth,pull_principal D a.principal⟩

theorem LogModification.on_square (a : LogModification I π)
    [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i ρ π)
    (k : IsCompact (closure (range i.val.base))) :
    LogResolution (extendIdeal i I) ρ := by
  have t := a.pull D
  refine ⟨t.smooth,?_,t.modification,t.principal⟩
  rw [extend_support]
  exact a.factored.on_square D k

theorem Restricts.invertible (a : Restricts π P₀) (c : Covers P₀)
    (v : ∀ j, Modules.Invertible (extendIdeal (P₀ j).map I).asModule) :
    Modules.Invertible (extendIdeal π I).asModule := by
  apply invertible_iff_local.mpr
  intro x
  obtain ⟨j,D,p,rfl⟩ := a.cover c x
  apply generator_from_open D.lift _ p
  rw [← extend_comp,D.comm]
  exact v j

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
