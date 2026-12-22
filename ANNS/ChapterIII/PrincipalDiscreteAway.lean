module

public import ANNS.ChapterIII.PrincipalDiscretePull
public import ANNS.ChapterIII.ModificationComplement

/-! # ANNS III.2.71–72. Previous exceptional divisors are preserved away from a new center -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
open Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.VanishingOrder IsLocalRing ComplexTangent
open PointBlowup
open QuotientCoherence (germAt)
open scoped ENat nonZeroDivisors
variable {n m k : ℕ} {I : DefiningIdeal R} {x : R.space}
open IdentityGluing
open Crossings LocalCoordinates
variable {W Z : Set R.space} {π : T ⟶ R} {ρ : S ⟶ T}

theorem simple_away (a : Over π Z) (g : IsComplexManifold T)
    (hs : Disjoint W Z) (h : Simple R W) : Simple T (π.val.base ⁻¹' W) := by
  have := a.open_comp
  have hw : W ⊆ range (Modification.incl π a.analytic ≫ π).val.base := by
    rw [a.range]
    exact fun _ hx hz => Set.disjoint_left.mp hs hx hz
  have h₁ := simple_pull _ (example_2_3_open g (above π a.analytic)) hw h
  apply simple_in (Modification.incl π a.analytic) g (analytic_preimage h.1.1.2.1 π) _ h₁
  exact fun y hy => ⟨⟨y,fun hz => Set.disjoint_left.mp hs hy hz⟩,rfl⟩

theorem stalk_away (a : Over π Z) (y : T.space) (hy : π.val.base y ∉ Z) :
    Function.Surjective (Pullback.sharp π y) := by
  have := a.open_comp
  let i := Modification.incl π a.analytic
  let q : (T.restrict (above π a.analytic)).space := ⟨y,hy⟩
  intro b
  obtain ⟨c,hc⟩ := (openStalk (i ≫ π) q).surjective (Pullback.sharp i q b)
  refine ⟨c,(openStalk i q).injective ?_⟩
  change Pullback.sharp i q (Pullback.sharp π (i.val.base q) c) = Pullback.sharp i q b
  change Pullback.sharp (i ≫ π) q c = Pullback.sharp i q b at hc
  rw [sharp_comp] at hc
  exact hc

theorem reduction_away (a : Over π Z) {y : T.space} (hy : π.val.base y ∉ Z)
    (b : ReducesPower (I.atPoint (π.val.base y)) m) :
    ReducesPower ((extendIdeal π I).atPoint y) m := by
  rw [extended_stalk]
  exact b.map _ (stalk_away a y hy)

theorem principal_pull (π : T ⟶ R) {y : T.space}
    (a : (I.atPoint (π.val.base y)).IsPrincipal) :
    ((extendIdeal π I).atPoint y).IsPrincipal := by
  rw [extended_stalk]
  obtain ⟨z,hz⟩ := (Submodule.isPrincipal_iff _).mp a
  change I.atPoint (π.val.base y) = Ideal.span {z} at hz
  rw [hz,Ideal.map_span,image_singleton]
  exact ⟨⟨_,rfl⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
