module

public import ANNS.ChapterIII.ParallelTower

/-! # ANNS III.2.71–72. Decomposing a space into clopen fibres of locally constant labels -/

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

attribute [local instance] Family.open_enter
variable (P : Family ι R) (Q : Family ι S)

structure Family.Partition : Prop where
  opened : ∀ i, LocallyRingedSpace.IsOpenImmersion (P.proj i).val
  covers : ∀ x : R.space, ∃ (i : ι) (p : (P.obj i).space), (P.proj i).val.base p = x
  apart : ∀ i j (p : (P.obj i).space) (q : (P.obj j).space),
    (P.proj i).val.base p = (P.proj j).val.base q → i = j

theorem Family.projection_open (a : P.Partition) :
    LocallyRingedSpace.IsOpenImmersion P.projection.val := by
  apply P.open_of_enter
  · intro x y e
    obtain ⟨i,p,rfl⟩ := P.covered x
    obtain ⟨j,q,rfl⟩ := P.covered y
    rw [P.project,P.project] at e
    have he := a.apart i j p q e
    subst j
    let _ := a.opened i
    rw [(embedding (P.proj i)).injective e]
  intro i
  rw [P.enter_projection]
  exact a.opened i

theorem Family.projection_iso (a : P.Partition) :
    ∃ e : P.total ≅ R, e.hom = P.projection := by
  let _ := P.projection_open a
  apply onto_iso
  intro x
  obtain ⟨i,p,rfl⟩ := a.covers x
  exact ⟨_,P.project i p⟩

theorem Family.projection_over (a : P.Partition) (h : IsComplexSpace R) (hr : Reduced R) :
    Over P.projection ∅ := by
  let _ := P.projection_open a
  obtain ⟨e,he⟩ := P.projection_iso a
  exact he ▸ iso_over (space_out P.projection h) h
    (ReducedFunctions.reduced_open P.projection hr) hr e

variable {b : R.space → ι}

def region (h : IsLocallyConstant b) (i : ι) : Opens R.space := ⟨b ⁻¹' {i},h {i}⟩

def fibres (h : IsLocallyConstant b) : Family ι R where
  obj i := R.restrict (region h i)
  proj i := inclusion R (region h i)

theorem partition (h : IsLocallyConstant b) : (fibres h).Partition := by
  refine ⟨fun i => OpenLift.incl_open _ _,fun x => ⟨b x,⟨x,rfl⟩,rfl⟩,?_⟩
  intro i j p q e
  have hi : b (((fibres h).proj i).val.base p) = i := p.property
  have hj : b (((fibres h).proj j).val.base q) = j := q.property
  exact hi.symm.trans ((congrArg b e).trans hj)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
