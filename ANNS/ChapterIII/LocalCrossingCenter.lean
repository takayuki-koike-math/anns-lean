module

public import ANNS.ChapterIII.LocalCrossingPiece

/-! # ANNS III.2.71–72. Centering a local model without changing its exceptional labels -/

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

theorem Piece.trim (h : IsComplexSpace R) (hx : x ∈ a.region) :
    ∃ b : Piece E, x ∈ b.region ∧ b.parts.card = Depth.count R x ∧ b.region ⊆ a.region := by
  obtain ⟨p,rfl⟩ := hx
  let z := (embed a.walls a.parts).val.base p
  let B := here a.walls a.parts z
  obtain ⟨V,hv,he⟩ := omit_absent a.good z a.parts
  let i := inclusion a.ambient V
  obtain ⟨t⟩ := open_union a.good i he
  have e (j : σ) :
      (t.lift ≫ a.enter).val.base ⁻¹' E j =
      (embed (Monomial.inverse i a.walls) B).val.base ⁻¹' (Monomial.inverse i a.walls) (a.side j) := by
    change t.lift.val.base ⁻¹' (a.enter.val.base ⁻¹' E j) = _
    rw [a.marks]
    ext q
    exact Iff.of_eq (congrArg (fun y => y ∈ a.walls (a.side j)) (t.point q))
  let b : Piece E := ⟨_,_,a.fin,Monomial.inverse i a.walls,a.good.restrict i,B,a.side,
    fun j hj => a.apart j (here_subset _ _ _ hj),t.lift ≫ a.enter,comp_open _ _,e⟩
  refine ⟨b,?_,(a.number h p).symm,?_⟩
  · have hi : z ∈ range i.val.base := by rw [OpenLift.incl_range]; exact hv
    obtain ⟨q,hq⟩ := t.above (x := p) hi
    exact ⟨q,congrArg a.enter.val.base hq⟩
  rintro _ ⟨q,rfl⟩
  exact ⟨t.lift.val.base q,rfl⟩

theorem Charts.center (b : Charts E) (h : IsComplexSpace R) (x : R.space) :
    ∃ a : Piece E, x ∈ a.region ∧ a.parts.card = Depth.count R x := by
  obtain ⟨a,ha⟩ := b x
  obtain ⟨u,hu,he,_⟩ := a.trim h ha
  exact ⟨u,hu,he⟩

theorem Charts.two (b : Charts E) (h : IsComplexSpace R) :
    atLeast R 2 = singular R := by
  ext x
  obtain ⟨a,p,rfl⟩ := b x
  exact (Set.ext_iff.mp ((a.locus h 2).trans a.singular.symm) p)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
