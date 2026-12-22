module

public import ANNS.ChapterIII.BlowupGluingProper

/-! # ANNS III.2.71–72. Invertibility and unique lifting on each generating region -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Gluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback
open Product (Admits)
open ANNS.ChapterIII.Coherence
attribute [local instance] OpenLift.incl_open
variable {R T S L : LocRingSpC} {I : DefiningIdeal R}

attribute [local instance] Piece.enter_open
variable {ι : Type} (P : ι → Piece I)

attribute [local instance] enter_open

open Descent

theorem invertible : Modules.Invertible (extendIdeal (projection P) I).asModule := by
  apply invertible_iff_local.mpr
  intro x
  obtain ⟨i,p,rfl⟩ := cover P x
  apply generator_from_open (enter P i) _ p
  rw [← extend_comp,enter_proj]
  exact (P i).inv

theorem over_region (f : T ⟶ R) (h : IsComplexSpace T)
    (hi : Modules.Invertible (extendIdeal f I).asModule)
    (i : ι) (hs : ∀ x, f.val.base x ∈ (P i).region) :
    ∃! g : T ⟶ total P, g ≫ projection P = f := by
  obtain ⟨u,hu,hv⟩ := (P i).universal f h hi hs
  refine ⟨u ≫ enter P i,?_,?_⟩
  · exact (Category.assoc _ _ _).trans
      ((congrArg (fun v => u ≫ v) (enter_proj P i)).trans hu)
  intro g he
  have hx : range g.val.base ⊆ range (enter P i).val.base := by
    rw [enter_range]
    rintro _ ⟨p,rfl⟩
    change (g ≫ projection P).val.base p ∈ (P i).region
    rw [he]
    exact hs p
  let w := OpenLift.factor (enter P i) g hx
  have hw : w ≫ enter P i = g := OpenLift.factor_comp _ _ hx
  have ha : w = u := hv w (by
    change w ≫ (P i).proj = f
    rw [← enter_proj P i,← Category.assoc,hw,he])
  exact hw.symm.trans (congrArg (fun m => m ≫ enter P i) ha)

theorem local_unique (c : Covers P) (f : T ⟶ R) (h : IsComplexSpace T)
    (hi : Modules.Invertible (extendIdeal f I).asModule)
    {u v : T ⟶ total P} (hu : u ≫ projection P = f) (hv : v ≫ projection P = f) : u = v := by
  apply Descent.hom_ext
  intro x
  obtain ⟨i,hi'⟩ := c (f.val.base x)
  let V := Pullback.pre f (P i).region
  let j := inclusion T V
  have hk : Modules.Invertible (extendIdeal (j ≫ f) I).asModule := by
    rw [extend_comp]
    exact invertible_pull j hi
  refine ⟨_,j,OpenLift.incl_open _ _,⟨⟨x,hi'⟩,rfl⟩,?_⟩
  exact (over_region P (j ≫ f) (space_out j h) hk i (fun y => y.property)).unique
    ((Category.assoc _ _ _).trans (congrArg (fun g => j ≫ g) hu))
    ((Category.assoc _ _ _).trans (congrArg (fun g => j ≫ g) hv))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Gluing
