module

public import ANNS.ChapterIII.CenterIdealModel

/-! # ANNS III.2.71–72. Comparison of the extended ideal with the reduced exceptional ideal on a common chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1685000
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

theorem descend {A B : DefiningIdeal R} (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] (he : extendIdeal i A = extendIdeal i B)
    (hx : x ∈ range i.val.base) : A.atPoint x = B.atPoint x := by
  obtain ⟨y,rfl⟩ := hx
  have ht := congrArg (fun J : DefiningIdeal T => J.atPoint y) he
  change (extendIdeal i A).atPoint y = (extendIdeal i B).atPoint y at ht
  rw [extended_stalk,extended_stalk] at ht
  have h := congrArg (Ideal.comap (Pullback.sharp i y)) ht
  rwa [Ideal.comap_map_of_bijective (Pullback.sharp i y) (openStalk i y).bijective,
    Ideal.comap_map_of_bijective (Pullback.sharp i y) (openStalk i y).bijective] at h

theorem pull_across {G C : LocRingSpC} {i : G ⟶ R} {j : G ⟶ L} {u : C ⟶ G}
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion j.val]
    (a : IdentityGluing.Square i u π) (b : IdentityGluing.Square j u ρ)
    {W : Set L.space} (he : i.val.base ⁻¹' Z = j.val.base ⁻¹' W)
    (eq : extendIdeal ρ (vanishing L W) = vanishing S (ρ.val.base ⁻¹' W)) :
    extendIdeal a.lift (extendIdeal π (vanishing R Z)) =
      extendIdeal a.lift (vanishing T (π.val.base ⁻¹' Z)) := by
  rw [a.ideal,IdentityGluing.vanishing_pull,he,
    ← IdentityGluing.vanishing_pull j,← b.ideal,eq,
    IdentityGluing.vanishing_pull,IdentityGluing.vanishing_pull,
    ← b.compare_set,← a.compare_set,he]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
