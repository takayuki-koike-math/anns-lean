module

public import ANNS.ChapterIII.PrincipalDiscretePoints

/-! # ANNS III.2.71–72. Principalization over disjoint closed pieces -/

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

theorem AlongSet.comp (a : AlongSet I π W n)
    (b : AlongSet (extendIdeal π I) ρ (π.val.base ⁻¹' Z) m)
    (hz : AnalyticSubset R Z) (hd : Dense (W ∪ Z)ᶜ) (hs : Disjoint W Z) :
    AlongSet I (ρ ≫ π) (W ∪ Z) (n+m) := by
  have h := (a.steps.enlarge (show W ⊆ W ∪ Z from subset_union_left)).comp
    (b.steps.enlarge (preimage_mono subset_union_right))
  have hu := Branches.analytic_union a.modification.analytic hz
  refine ⟨b.smooth,h,h.over hu hd,?_,?_⟩
  · change Simple S (ρ.val.base ⁻¹' (π.val.base ⁻¹' (W ∪ Z)))
    rw [preimage_union,preimage_union]
    have h₁ := (disjoint_preimage_iff a.modification.onto).mpr hs
    exact simple_disjoint (simple_away b.modification b.smooth h₁ a.crossings) b.crossings
      ((disjoint_preimage_iff b.modification.onto).mpr h₁)
  intro y hy
  rw [extend_comp]
  rcases hy with hy|hy
  · exact principal_pull ρ (a.principal _ hy)
  exact b.principal _ hy

theorem AlongSet.toResolution (a : AlongSet I π I.support n)
    (hi : I.IsCoherent) : LogResolution I π := by
  refine ⟨a.smooth,⟨n,a.steps⟩,a.modification,?_,a.crossings⟩
  apply invertible_of_principal_stalks a.smooth (extend_finite π hi.1)
  · rw [extend_support]
    exact a.modification.dense
  intro y
  by_cases hy : π.val.base y ∈ I.support
  · exact a.principal y hy
  rw [DefiningIdeal.off_support _ (by rw [extend_support]; exact hy)]
  infer_instance

theorem AlongSet.of_resolution (a : LogResolution I π) :
    ∃ n, AlongSet I π I.support n := by
  obtain ⟨n,t⟩ := a.steps
  refine ⟨n,a.smooth,t,a.proper,a.principal.normal,?_⟩
  · intro y _
    obtain ⟨z,_,e⟩ := (invertible_iff_local.mp a.principal.invertible).germs y
    exact ⟨⟨z,e⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
