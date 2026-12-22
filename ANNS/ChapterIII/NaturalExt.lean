module

public import ANNS.ChapterIII.NaturalObstruction

/-! # ANNS III.2.71–72. Morphism extensionality on a reduced complex space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower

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
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open Reduction Monomial.Separation SurfaceDescent.Curve
variable {A B C K : Set R.space} {W Y : Set T.space} {P : Set S.space}
variable {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}

theorem equal_base (h : IsComplexSpace S) (r : Reduced S)
    {a b : S ⟶ R} (e : ∀ z : S.space, a.val.base z = b.val.base z) : a = b := by
  have d : a.val.base = b.val.base := ConcreteCategory.hom_ext _ _ e
  apply Subtype.ext
  apply LocallyRingedSpace.Hom.ext'
  refine PresheafedSpace.ext (X := S.space.toPresheafedSpace)
    (Y := R.space.toPresheafedSpace) _ _ d ?_
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro s
  let U := V.unop
  have l : pre b U ≤ pre a U := by unfold pre; rw [d]
  change S.space.presheaf.map (homOfLE l).op (a.val.c.app (op U) s) = b.val.c.app (op U) s
  apply ReducedFunctions.ext h r
  intro p
  rw [value_res,LocRingSpC.remark_3_95,LocRingSpC.remark_3_95]
  congr 2
  exact Subtype.ext (e p.val)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower
