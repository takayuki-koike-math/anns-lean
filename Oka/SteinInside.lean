module

public import Oka.SteinSolve

/-! Passing to an open subset twice, with explicit comparison of sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Presentation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf SiteSections Stein
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I J : Type} {U V W : Opens X} {A : Functions X}


theorem down_stein (i : W ≤ U) (h : SteinOpen A W) :
    SteinOpen (onOpen A U) (Open.down U W) := by
  let L := Open.down U W
  let j : L ≃ₜ W :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun y => ⟨⟨y.val,i y.property⟩,y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  let C := onOpen (onOpen A U) L
  have ch : Chart C (onOpen A W) j := by
    constructor
    · exact j.isOpenEmbedding
    · intro V P he b
      have k : Open.up U (Open.up L V) ≤ Open.up W P := by
        rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
        exact ⟨j x,he hx,rfl⟩
      exact ⟨ρ A.R k b,fun _ _ => A.res k _ b⟩
    · intro V a
      let P : Opens W := ⟨j '' V,j.isOpenMap _ V.isOpen⟩
      have k : Open.up W P ≤ Open.up U (Open.up L V) := by
        rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
        exact ⟨x.val,⟨x,hx,rfl⟩,rfl⟩
      refine ⟨P,ρ A.R k a,rfl,fun x hx => ?_⟩
      exact (A.res k ⟨(j x).val,(Open.up_mem W (j x)).mpr hx⟩ a).symm
  apply ch.stein h
  intro K hK
  apply (j.isCompact_preimage.mpr (IsStein.convex h _ (hK.image j.continuous))).of_isClosed_subset
    (C.hull_closed _)
  exact hull_maps (A := C) (B := onOpen A W) (j := j) ch.globals

theorem compact_down (h : closure (V : Set X) ⊆ U) (hv : IsCompact (closure (V : Set X))) :
    IsCompact ((Subtype.val : U → X) ⁻¹' closure (V : Set X)) := by
  apply U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff.mpr
  have eq : (Subtype.val : U → X) '' (Subtype.val ⁻¹' closure (V : Set X)) =
      closure (V : Set X) := image_preimage_eq_of_subset (by rwa [Subtype.range_val])
  exact (congrArg IsCompact eq).mpr hv

end Oka.Grauert.Presentation
