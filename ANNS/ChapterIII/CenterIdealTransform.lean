module

public import ANNS.ChapterIII.CenterIdealCondition

/-! # ANNS III.2.71–72. Transforming an ideal by the normal-direction test at a single stalk -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1690000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {D : Opens (H (n+1))} {p : D}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open PointPrincipal

/-- A test carried out only on the germs downstairs. -/
def Test (I : DefiningIdeal R) (Z : Set R.space) (x : R.space) (m : ℕ) : Prop :=
  Criterion (R.germValue x) (I.atPoint x) ((vanishing R Z).atPoint x) m

theorem Test.on_open (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : Test I Z (i.val.base y) m) : Test (extendIdeal i I) (i.val.base ⁻¹' Z) y m := by
  unfold Test at *
  rw [← IdentityGluing.vanishing_pull,extended_stalk,extended_stalk]
  exact a.map (Pullback.sharp i y) (RingHom.ext fun s => Puncture.sharp_residue i y s)

theorem Test.power (e : I.atPoint x = (vanishing R Z).atPoint x ^ m) : Test I Z x m :=
  Or.inl (Reduces.power e)

theorem transform (h : IsComplexManifold R) (a : Stage π Z)
    (t : Test I Z (π.val.base y) m) :
    (extendIdeal π I).atPoint y = (vanishing T (π.val.base ⁻¹' Z)).atPoint y ^ m := by
  have := Components.domain ((manifold h a).chart y)
  have hv := (universal a).invertible
  obtain ⟨s,_,hs⟩ := (invertible_iff_local.mp hv).germs y
  have hp : ((extendIdeal π (vanishing R Z)).atPoint y).IsPrincipal := ⟨⟨s,hs⟩⟩
  have hn := nonzero_stalk hv y
  rw [extended_stalk] at hp hn
  rw [extended_stalk,← total_stalk_eq h a]
  exact Criterion.equality t (Pullback.sharp π y)
    (RingHom.ext fun z => Puncture.sharp_residue π y z)
    (fun z hz => by_contra fun h => hz ((T.germValue_eq_zero y z).mpr h)) hp hn

theorem principal (h : IsComplexManifold R) (a : Stage π Z)
    (t : Test I Z (π.val.base y) m) : ((extendIdeal π I).atPoint y).IsPrincipal := by
  have hv := (universal a).invertible
  rw [total_ideal h a] at hv
  obtain ⟨s,_,hs⟩ := (invertible_iff_local.mp hv).germs y
  rw [transform h a t,hs,Ideal.span_singleton_pow]
  exact ⟨⟨_,rfl⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
