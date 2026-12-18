module

public import ANNS.ChapterIII.HolomorphicDisks

/-! # ANNS III.2.88. The image of a source chart under an open immersion. Both evaluations are taken from the original structure sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

open ANNS.OneVariable Tangent Metric

open LocRingSpC Oka.Grauert

variable (i : T ⟶ R) [hi : LocallyRingedSpace.IsOpenImmersion i.val]
    (V' : Opens T.space)

def intoImage : V' ≃ₜ imageOpen i V' :=
  (show Topology.IsEmbedding i.val.base from hi.base_open.isEmbedding).homeomorphImage (V' : Set T.space)

theorem intoImage_val (p : V') : (intoImage i V' p).val = i.val.base p.val := rfl

theorem image_chart (h : IsComplexSpace R) (hr : Reduced R) (ht : IsComplexSpace T) :
    Oka.Grauert.Chart (onOpen (ReducedFunctions.functions ht (ReducedFunctions.reduced_open i hr)) V')
      (onOpen (ReducedFunctions.functions h hr) (imageOpen i V')) (intoImage i V') where
  emb := (intoImage i V').isOpenEmbedding
  pull := by
    intro W Z hm b
    let D := Open.up (imageOpen i V') Z
    let S := Open.up V' W
    have k : S ≤ (Opens.map i.val.base).obj D := by
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨intoImage i V' y,hm hy,rfl⟩
    let t : Sections T.space ((Opens.map i.val.base).obj D) := i.val.c.app (op D) b
    refine ⟨T.space.presheaf.map (homOfLE k).op t,fun x _ ↦ ?_⟩
    let p : S := ⟨x.val.val,x.val,x.property,rfl⟩
    exact (LocRingSpC.value_res (X := T) k t p).trans
      (LocRingSpC.remark_3_95 i (V := D) ⟨p.val,k p.property⟩ b)
  forward := by
    intro W s
    let e := intoImage i V'
    let Z : Opens (imageOpen i V') := ⟨e '' (W : Set V'),e.isOpenMap _ W.isOpen⟩
    let S := Open.up V' W
    let D := Open.up (imageOpen i V') Z
    have k : D ≤ imageOpen i S := by
      rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
      exact ⟨p.val,⟨p,hp,rfl⟩,rfl⟩
    let t := LocRingSpC.extend i S s
    refine ⟨Z,R.space.presheaf.map (homOfLE k).op t,rfl,fun p hp ↦ ?_⟩
    let x : S := ⟨p.val.val,p.val,p.property,rfl⟩
    let y : D := ⟨(e p.val).val,e p.val,hp,rfl⟩
    exact ((LocRingSpC.value_res (X := R) k t y).trans
      (LocRingSpC.value_extend i S s x)).symm

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
