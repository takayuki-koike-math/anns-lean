module

public import ANNS.ChapterII.TransitionRefinement
public import ANNS.ChapterII.FlatExtensionClass
public import ANNS.ChapterI.CousinPullback

/-! # II.3.117. Actual flat transition functions on subsets of an ambient family -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
variable {X : TopCat.{0}}

namespace FlatClass
open OrderedCech.Comparison.Trace
namespace Extension
open scoped Classical
variable {ι : Type} {G : Type} [CommGroup G] [TopologicalSpace G]
    {Z D : Set X} {U : ι → Opens X}

def along (h : Z ⊆ D) : C(↥Z,↥D) := ⟨fun z ↦ ⟨z.val,h z.property⟩,
  continuous_subtypeVal.subtype_mk _⟩

omit [TopologicalSpace G] in
theorem trace_local (Z : Set X) (a : A (sheaf X G) U 1) (i j : ι) :
    IsLocallyConstant (fun x : ↥((tr Z (U i) : Set (TopCat.of Z)) ∩ tr Z (U j)) ↦
      (value a i j x.val.val).toMul) :=
  ((value_local a i j).comp Additive.toMul).comp_continuous
    (show Continuous (fun x : ↥((tr Z (U i) : Set (TopCat.of Z)) ∩ tr Z (U j)) ↦
      (⟨x.val.val,x.property⟩ : ↥((U i : Set X) ∩ U j))) from
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)

def onSubset (hu : Z ⊆ (iSup U : Opens X)) (a : A (sheaf X G) U 1)
    (ha : d (sheaf X G) U 1 a = 0) : Cocycle ι (TopCat.of Z) G where
  U := sets (tr Z ∘ U)
  isOpen_U i := (tr Z (U i)).isOpen
  cover := covers ((tr_cover_iff Z U).mpr hu)
  transition i j x := (value a i j x.val).toMul
  continuousOn_transition i j :=
    continuousOn_iff_continuous_domRestrict.mpr (trace_local Z a i j).continuous
  cocycle i j k x hi hj hk := congrArg Additive.toMul (value_add a ha i j k x.val hi hj hk)

theorem onSubset_flat (hu : Z ⊆ (iSup U : Opens X)) (a : A (sheaf X G) U 1)
    (ha : d (sheaf X G) U 1 a = 0) : (onSubset hu a ha).IsFlat :=
  trace_local Z a

theorem cech_onSubset (hu : Z ⊆ (iSup U : Opens X)) (a : A (sheaf X G) U 1)
    (ha : d (sheaf X G) U 1 a = 0) :
    cech (onSubset hu a ha) (onSubset_flat hu a ha) =
      globalTrace Z (Additive G) 1 hu (cl a ha) := by
  rw [globalTrace_cl]
  apply congrArg (leg (GX (TopCat.of Z) (Additive G)).obj 1 ((tr_cover_iff Z U).mpr hu))
  refine cl_eq_mk _ _ _ _ ?_
  funext t
  refine Eq.trans ?_ (traceMap_apply Z (Additive G) (meet U t) (a t)).symm
  apply Subtype.ext
  funext x
  exact value_eq a t ⟨x.val.val,x.property⟩

theorem pullback_onSubset (h : Z ⊆ D) (hu : D ⊆ (iSup U : Opens X))
    (a : A (sheaf X G) U 1) (ha : d (sheaf X G) U 1 a = 0) :
    (onSubset hu a ha).pullback (along h) = onSubset (h.trans hu) a ha := rfl

end Extension
end FlatClass
end ANNS.ChapterII.Transition
