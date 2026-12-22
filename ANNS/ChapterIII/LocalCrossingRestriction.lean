module

public import ANNS.ChapterIII.LocalCrossingNeighbourhood

/-! # ANNS III.2.71–72. Normal crossings are preserved by open restriction and transport -/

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

theorem Charts.restrict (g : Charts E) (c : T ⟶ R)
    [hc : LocallyRingedSpace.IsOpenImmersion c.val] : Charts (Monomial.inverse c E) := by
  intro y
  obtain ⟨a,ha⟩ := g (c.val.base y)
  obtain ⟨b,hb⟩ := a.intersect (OpenLift.image c)
  have he : b.region ⊆ range c.val.base := hb.le.trans inter_subset_right
  obtain ⟨u,hu,eq⟩ := sub_open b.enter c he
  have e (j : σ) : u.val.base ⁻¹' Monomial.inverse c E j =
      (embed b.walls b.parts).val.base ⁻¹' b.walls (b.side j) := by
    change (u ≫ c).val.base ⁻¹' E j = _
    rw [eq,b.marks]
  let v : Piece (Monomial.inverse c E) :=
    ⟨_,_,b.fin,b.walls,b.good,b.parts,b.side,b.apart,u,hu,e⟩
  obtain ⟨z,hz⟩ := hb.ge (show c.val.base y ∈ a.region ∩ (OpenLift.image c : Set R.space)
    from ⟨ha,mem_range_self _⟩)
  exact ⟨v,z,hc.base_open.injective
    ((congrArg (fun f : b.obj ⟶ R => f.val.base z) eq).trans hz)⟩

theorem NC.restrict (g : NC R) (c : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion c.val] :
    NC T := by
  have he : Monomial.inverse c (noMarks R) = noMarks T := funext fun j => j.elim
  rw [NC,← he]
  exact Charts.restrict g c

theorem NC.iso (e : T ≅ R) : NC T ↔ NC R := by
  let _ := iso_open e
  let _ := iso_open e.symm
  exact ⟨fun g => g.restrict e.symm.hom,fun g => g.restrict e.hom⟩

theorem Bounded.restrict (b : Bounded R n) (h : IsComplexSpace R)
    (c : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion c.val] : Bounded T n := by
  intro y
  rw [← count_open c h (space_out c h)]
  exact b _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
