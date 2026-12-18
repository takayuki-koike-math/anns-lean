module

public import ANNS.ChapterIII.ReducedFunctionSheaf
public import ANNS.ChapterIII.OpenFactorization

/-! # ANNS III.2.45. The inverse of an open immersion on its image as an Oka chart -/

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

namespace ReducedFunctions

open Oka Oka.Stein

open Oka.Grauert LocRingSpC
variable (i : T ⟶ R) [hi : LocallyRingedSpace.IsOpenImmersion i.val]

def inverse : (OpenLift.image i) ≃ₜ T.space :=
  (show Topology.IsEmbedding i.val.base from hi.base_open.isEmbedding).toHomeomorph.symm

theorem inverse_val (p : OpenLift.image i) : i.val.base (inverse i p) = p.val :=
  congrArg Subtype.val ((inverse i).symm_apply_apply p)

theorem open_chart (h : IsComplexSpace R) (hr : Reduced R) (ht : IsComplexSpace T) :
    Oka.Grauert.Chart (onOpen (functions h hr) (OpenLift.image i))
      (functions ht (reduced_open i hr)) (inverse i) where
  emb := (inverse i).isOpenEmbedding
  pull := by
    intro U V hv b
    let W := Oka.Stein.Open.up (OpenLift.image i) U
    have k : W ≤ imageOpen i V := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨inverse i x,hv hx,inverse_val i x⟩
    let t := LocRingSpC.extend i V b
    refine ⟨R.space.presheaf.map (homOfLE k).op t,fun x hx ↦ ?_⟩
    let p : W := ⟨x.val.val,⟨x.val,x.property,rfl⟩⟩
    have he : (⟨p.val,k p.property⟩ : imageOpen i V) =
        ⟨i.val.base (inverse i x.val),⟨_,hx,rfl⟩⟩ := Subtype.ext (inverse_val i x.val).symm
    exact (AnalyticGeometry.value_res k t p).trans
      ((congrArg (fun z : imageOpen i V ↦ R.value z t) he).trans
        (LocRingSpC.value_extend i V b ⟨_,hx⟩))
  forward := by
    intro U a
    let W := Oka.Stein.Open.up (OpenLift.image i) U
    let V := (Opens.map i.val.base).obj W
    refine ⟨V,i.val.c.app (op W) a,?_,?_⟩
    · ext y
      constructor
      · rintro ⟨p,hp,he⟩
        refine ⟨p,hp,hi.base_open.injective ((inverse_val i p).trans he)⟩
      rintro ⟨p,hp,rfl⟩
      exact ⟨p,hp,(inverse_val i p).symm⟩
    intro x hx
    let p : W := ⟨x.val.val,⟨x.val,x.property,rfl⟩⟩
    have he : (⟨i.val.base (inverse i x.val),hx⟩ : W) = p :=
      Subtype.ext (inverse_val i x.val)
    exact ((LocRingSpC.remark_3_95 i (V := W) ⟨_,hx⟩ a).trans
      (congrArg (fun z : W ↦ R.value z a) he)).symm

end ReducedFunctions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
