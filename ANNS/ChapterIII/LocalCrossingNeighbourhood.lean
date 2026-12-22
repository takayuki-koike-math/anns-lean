module

public import ANNS.ChapterIII.LocalCrossingConstant

/-! # ANNS III.2.71–72. Intersecting a chart with an arbitrary open neighbourhood -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing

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
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

open Branches Reduction
variable {A B : Finset ι} {i j : ι} {W : Set R.space}

open Separation
variable {P Q : SetGerm R x} {c : T ⟶ R} {b : S ⟶ R}

open Depth
variable {k d : ℕ} {E : σ → Set R.space}

attribute [local instance] Piece.immersion Piece.fin
variable (a : Piece E)

open Dimension
open scoped ENat

theorem Piece.intersect (V : Opens R.space) :
    ∃ b : Piece E, b.region = a.region ∩ (V : Set R.space) := by
  let J := defining a.walls a.parts
  let O : Opens J.base := (Opens.map a.enter.val.base).obj V
  obtain ⟨W,hw⟩ := J.pre_surjective O
  let i := inclusion a.ambient W
  obtain ⟨t⟩ := open_union a.good i (selected_inverse i a.walls a.parts)
  have e (j : σ) :
      (t.lift ≫ a.enter).val.base ⁻¹' E j =
      (embed (Monomial.inverse i a.walls) a.parts).val.base ⁻¹'
        (Monomial.inverse i a.walls) (a.side j) := by
    change t.lift.val.base ⁻¹' (a.enter.val.base ⁻¹' E j) = _
    rw [a.marks]
    ext q
    exact Iff.of_eq (congrArg (fun y => y ∈ a.walls (a.side j)) (t.point q))
  let b : Piece E := ⟨_,_,a.fin,Monomial.inverse i a.walls,a.good.restrict i,a.parts,
    a.side,a.apart,t.lift ≫ a.enter,comp_open _ _,e⟩
  have hr : range t.lift.val.base = (O : Set J.base) := by
    rw [t.full,OpenLift.incl_range,← hw]
    rfl
  refine ⟨b,?_⟩
  ext z
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨⟨t.lift.val.base q,rfl⟩,hr.le ⟨q,rfl⟩⟩
  rintro ⟨⟨p,rfl⟩,hp⟩
  obtain ⟨q,hq⟩ := hr.ge hp
  exact ⟨q,congrArg a.enter.val.base hq⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
