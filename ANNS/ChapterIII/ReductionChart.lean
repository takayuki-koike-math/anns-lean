module

public import ANNS.ChapterIII.ReductionOnBase

/-! # ANNS III.2.52. The two realizations of each reduced coordinate chart -/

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

namespace ThickModel

open Reduction Oka Oka.Stein

open Oka.Grauert (onOpen)

def pointHomeo (U : Opens R.space) : U ≃ₜ (nil R).pre U where
  toFun := point (R := R)
  invFun p := ⟨p.val.val,p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := point_continuous U
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

theorem chart (h : IsComplexSpace R) (U : Opens R.space) :
    Oka.Grauert.Chart (onOpen (functions h) U)
      (onOpen (ReducedFunctions.functions (complex h) (reduced R)) ((nil R).pre U))
      (pointHomeo U) where
  emb := (pointHomeo U).isOpenEmbedding
  pull := by
    intro S T hs b
    have k : (nil R).pre (Open.up U S) ≤ Open.up ((nil R).pre U) T := by
      intro z hz
      obtain ⟨x,hx,he⟩ := hz
      exact ⟨pointHomeo U x,hs hx,Subtype.ext he⟩
    refine ⟨(object R).space.presheaf.map (homOfLE k).op b,fun x hx ↦ ?_⟩
    let p : (nil R).pre (Open.up U S) :=
      ⟨(topology R).symm x.val.val,⟨x.val,x.property,rfl⟩⟩
    exact AnalyticGeometry.value_res (R := object R) k b p
  forward := by
    intro S a
    let T : Opens ((nil R).pre U) := ⟨pointHomeo U '' (S : Set U),
      (pointHomeo U).isOpenMap _ S.isOpen⟩
    have k : Open.up ((nil R).pre U) T ≤ (nil R).pre (Open.up U S) := by
      rintro _ ⟨y,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,rfl⟩
    refine ⟨T,(object R).space.presheaf.map (homOfLE k).op a,rfl,fun x hx ↦ ?_⟩
    let p : Open.up ((nil R).pre U) T :=
      ⟨(pointHomeo U x.val).val,⟨pointHomeo U x.val,hx,rfl⟩⟩
    exact (AnalyticGeometry.value_res (R := object R) k a p).symm

end ThickModel

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
