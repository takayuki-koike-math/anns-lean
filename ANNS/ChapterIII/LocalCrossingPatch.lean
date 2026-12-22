module

public import ANNS.ChapterIII.LocalCrossingBounds

/-! # ANNS III.2.71–72. From the original normal-crossing condition in III.2.69 to intrinsic presentations -/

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

theorem local_of_chart [Fintype ι] (k : IsComplexSpace T) (hr : Reduced T)
    (j : R ⟶ S)
    [LocallyRingedSpace.IsOpenImmersion j.val]
    {b : T ⟶ S} (hb : ClosedEmbedding.Presentation b)
    (h : Boundary D) (hy : b.val.base y ∈ range j.val.base)
    (he : selected D A = j.val.base ⁻¹' range b.val.base) : LocalPresentation T y := by
  obtain ⟨t⟩ := reduced_square k hr (complex h A) (red h A) hb
    (defining D A).presentation j ((embed_range h A).trans he)
  let p : Piece (noMarks T) :=
    ⟨R,ι,inferInstance,D,h,A,vacant ι,fun z => z.elim,t.lift,t.immersion,fun z => z.elim⟩
  exact presented_of_piece p (t.above hy)

theorem local_of_normalAt (k : IsComplexSpace T) (hr : Reduced T)
    (hc : ClosedEmbedding.Presentation c)
    (hn : NormalAt R (range c.val.base) (c.val.base y)) : LocalPresentation T y := by
  obtain ⟨p,s,_,he⟩ := hn
  obtain ⟨B,f,o,hf,_,hp,hi,eq⟩ := reframe p.center (Equiv.refl _) he
  let _ := comp_open f p.i
  apply local_of_chart (A := s) k hr (f ≫ p.i) hc (coordinate_boundary B)
    ⟨o,(congrArg p.i.val.base hp).trans p.atCenter⟩
  ext z
  change (∃ j ∈ s, (show B from z).val j = 0) ↔ p.i.val.base (f.val.base z) ∈ range c.val.base
  rw [hi]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  rw [eq]
  exact (add_eq_right).symm

theorem of_normal (k : IsComplexSpace T) (hr : Reduced T)
    (hc : ClosedEmbedding.Presentation c) (hn : Normal R (range c.val.base)) :
    NC T :=
  (nc_iff k hr).mpr fun y => local_of_normalAt k hr hc (hn.2 _ (mem_range_self y))

theorem hypersurface_nc (hn : Normal R W) : NC (vanishing R W).object := by
  have ht := hn.1.2.1
  have h := Reduction.canonical (example_2_31_i hn.1.1) ht
  apply of_normal h.2.1 h.2.2.1 (vanishing R W).presentation
  rwa [DefiningIdeal.inclusion_range,support_vanishing ht]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
