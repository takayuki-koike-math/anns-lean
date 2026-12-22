module

public import ANNS.ChapterIII.LocalCrossingStage

/-! # ANNS III.2.71–72. An intrinsic local condition with independent ambient embeddings at each point -/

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

def LocalPresentation (R : LocRingSpC) (x : R.space) : Prop :=
  ∃ (T : LocRingSpC) (i : T ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
    x ∈ range i.val.base ∧ ∃ (L : LocRingSpC) (b : T ⟶ L),
      ClosedEmbedding.Presentation b ∧ Labelled L (range b.val.base)

theorem presented_of_piece (a : Piece E) (hx : x ∈ a.region) :
    LocalPresentation R x := by
  refine ⟨_,a.enter,a.immersion,hx,a.ambient,embed a.walls a.parts,
    (defining a.walls a.parts).presentation,_,inferInstance,_,a.good.relabel (chosen a.parts),?_⟩
  exact (embed_range a.good a.parts).trans (selected_chosen _ _).symm

def vacant (ι : Type) : Empty ↪ ι := ⟨Empty.elim,fun a => a.elim⟩

theorem piece_of_presentation (h : IsComplexSpace R) (hr : Reduced R)
    (e : LocalPresentation R x) : ∃ a : Piece (noMarks R), x ∈ a.region := by
  obtain ⟨T,i,hi,⟨p,rfl⟩,L,b,hb,ι,t,D,u,he⟩ := e
  obtain ⟨f,_,_⟩ := equiv_union (space_out i h) (ReducedFunctions.reduced_open i hr) hb u he
  let _ : LocallyRingedSpace.IsOpenImmersion f.inv.val := iso_open f.symm
  let a : Piece (noMarks R) :=
    ⟨L,ι,t,D,u,Finset.univ,vacant ι,fun j => j.elim,f.inv ≫ i,
      comp_open _ _,fun j => j.elim⟩
  exact ⟨a,f.hom.val.base p,congrArg i.val.base
    (congrArg (fun g : T ⟶ T => g.val.base p) f.hom_inv_id)⟩

theorem nc_iff (h : IsComplexSpace R) (hr : Reduced R) :
    NC R ↔ ∀ x, LocalPresentation R x := by
  refine ⟨fun g x => ?_,fun f x => piece_of_presentation h hr (f x)⟩
  obtain ⟨a,ha⟩ := g x
  exact presented_of_piece a ha

theorem Charts.forget (g : Charts E) (h : IsComplexSpace R) (hr : Reduced R) : NC R := by
  apply (nc_iff h hr).mpr
  intro x
  obtain ⟨a,ha⟩ := g x
  exact presented_of_piece a ha

theorem nc_union [Fintype ι] (h : Boundary D) (A : Finset ι) : NC (unionSpace D A) := by
  let a : Piece (noMarks (unionSpace D A)) :=
    ⟨R,ι,inferInstance,D,h,A,vacant ι,fun j => j.elim,𝟙 _,
      iso_open (Iso.refl _),fun j => j.elim⟩
  exact fun x => ⟨a,x,rfl⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
