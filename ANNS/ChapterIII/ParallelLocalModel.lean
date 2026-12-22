module

public import ANNS.ChapterIII.ParallelNormalCrossing

/-! # ANNS III.2.71–72. Unlabelled local hypersurfaces on the singular locus suffice -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R T S L G : LocRingSpC} {ι : Type} {n k : ℕ}
variable {π : T ⟶ R} {Z : Set R.space}

open Monomial Monomial.Separation Monomial.LocalCrossing AnalyticGeometry.Codimension
variable {W : Set R.space} {c : T ⟶ R}

def LocalModel (R : LocRingSpC) (x : R.space) : Prop :=
  ∃ (T : LocRingSpC) (i : T ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
    x ∈ range i.val.base ∧ ∃ (L : LocRingSpC) (b : T ⟶ L),
      ClosedEmbedding.Presentation b ∧ Normal L (range b.val.base)

theorem local_iff (h : IsComplexSpace R) (hr : Reduced R) (x : R.space) :
    LocalModel R x ↔ LocalPresentation R x := by
  constructor
  · rintro ⟨T,i,hi,⟨p,rfl⟩,L,b,hb,hn⟩
    have k := space_out i h
    have r := ReducedFunctions.reduced_open i hr
    have e := (nc_iff k r).mp (embedded_nc k r hb hn) p
    exact e.image i
  rintro ⟨T,i,hi,hx,L,b,hb,hn⟩
  exact ⟨T,i,hi,hx,L,b,hb,hn.simple.1⟩

theorem model_iff (h : IsComplexSpace R) (hr : Reduced R) :
    NC R ↔ ∀ x ∈ singular R, LocalModel R x := by
  simp only [local_iff h hr]
  exact singular_iff h hr

theorem unlabelled_2_72 (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, LocalModel R x) : Resolved R :=
  normal_crossing h hr ((model_iff h hr).mpr g)

theorem near_set (h : IsComplexSpace R) (hr : Reduced R)
    {K : Set R.space} (g : ∀ x ∈ K ∩ singular R, LocalModel R x) :
    K ⊆ (goodPart R : Set R.space) ∧ Resolved (R.restrict (goodPart R)) := by
  let i := inclusion R (goodPart R)
  exact ⟨in_good fun x hx => (local_iff h hr x).mp (g x hx),
    normal_crossing (space_out i h) (ReducedFunctions.reduced_open i hr) (on_good h hr)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
