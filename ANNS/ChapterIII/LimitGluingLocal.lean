module

public import ANNS.ChapterIII.LimitGluingProper
public import ANNS.ChapterIII.OpenMapLocal

/-! # ANNS III.2.72. Unique lifts over a region and local uniqueness -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing
attribute [local instance] OpenLift.incl_open
variable {R T S L : LocRingSpC} {I : Test R}

attribute [local instance] Piece.enter_open
variable {ι : Type} (P : ι → Piece I)

attribute [local instance] enter_open

theorem over_region (f : T ⟶ R) (h : IsComplexSpace T)
    (hi : I.accepts f)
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
    (hi : I.accepts f)
    {u v : T ⟶ total P} (hu : u ≫ projection P = f) (hv : v ≫ projection P = f) : u = v := by
  apply StrictBlowup.Descent.hom_ext
  intro x
  obtain ⟨i,hi'⟩ := c (f.val.base x)
  let V := Cartier.Pullback.pre f (P i).region
  let j := inclusion T V
  have hk : I.accepts (j ≫ f) := I.restrict j hi
  refine ⟨_,j,OpenLift.incl_open _ _,⟨⟨x,hi'⟩,rfl⟩,?_⟩
  exact (over_region P (j ≫ f) (space_out j h) hk i (fun y => y.property)).unique
    ((Category.assoc _ _ _).trans (congrArg (fun g => j ≫ g) hu))
    ((Category.assoc _ _ _).trans (congrArg (fun g => j ≫ g) hv))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing
