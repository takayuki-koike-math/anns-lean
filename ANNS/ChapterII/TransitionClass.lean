module

public import ANNS.ChapterII.TransitionRefinement

/-! # II.3.85. Classification of flat bundles by the actual first Čech group -/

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
attribute [local instance] has_ext
variable {X : TopCat.{0}}

namespace FlatClass
open scoped Classical
variable {ι : Type} {G : Type} [CommGroup G] [TopologicalSpace G]
    {U : ι → Opens X}

theorem cech_surjective (x : Global (sheaf X G) 1) :
    ∃ (ι : Type) (c : Cocycle ι X G) (h : c.IsFlat), cech c h = x := by
  obtain ⟨D,z,rfl⟩ := global_rep (sheaf X G) 1 x
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  let c : Cocycle _ X G := {
    U := sets D.family
    isOpen_U i := (D.family i).isOpen
    cover := covers D.total
    transition i j x := (value a i j x).toMul
    continuousOn_transition i j := continuousOn_iff_continuous_domRestrict.mpr
      ((value_local a i j).comp Additive.toMul).continuous
    cocycle i j k x hi hj hk := congrArg Additive.toMul (value_add a ha i j k x hi hj hk) }
  have hc : c.IsFlat := fun i j ↦ (value_local a i j).comp Additive.toMul
  refine ⟨_,c,hc,congrArg (leg (sheaf X G).obj 1 D.total) (cl_eq_mk _ _ _ _ ?_)⟩
  funext t
  apply Subtype.ext
  funext y
  exact value_eq a t y

variable [IsTopologicalGroup G] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {F : Type} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [FaithfulSMul G F]

def classOfBundle (P : Presented X G F) := cech P.space.atlas.cocycle P.flat

theorem class_eq_iff (P Q : Presented X G F) :
    classOfBundle P = classOfBundle Q ↔ P.Isomorphic Q := by
  constructor
  · intro h
    obtain ⟨D,hD,hl⟩ := change_of_cech_eq P.flat Q.flat h
    exact P.space.atlas.flatIsomorphic_of_change Q.space.atlas P.flat Q.flat D hD hl
  · intro h
    let x := Classical.arbitrary X
    obtain ⟨i,hi⟩ := P.space.atlas.cover x
    obtain ⟨j,hj⟩ := Q.space.atlas.cover x
    have he := P.space.atlas.conjugate_of_flatIsomorphic Q.space.atlas P.flat Q.flat i j hi hj h
    rw [Flat.regular _ _ F i hi,Flat.regular _ _ F j hj] at he
    obtain ⟨D,hD,hl⟩ := gauge_of_conjugate _ _ P.flat Q.flat i j hi hj he
    exact cech_eq_of_change P.flat Q.flat D hD hl

def classify (X : TopCat.{0}) [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (G F : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [FaithfulSMul G F] :
    Classes X G F → Global (sheaf X G) 1 :=
  Quotient.lift classOfBundle (fun P Q h ↦ (class_eq_iff P Q).mpr h)

/-- Classification with no local simple-connectivity, paracompactness or triangulation
assumption. Both sides use the transition convention of I.7.26. -/
def remark_3_85 (X : TopCat.{0}) [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (G F : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [FaithfulSMul G F] :
    Classes X G F ≃ Global (sheaf X G) 1 := by
  refine Equiv.ofBijective (classify X G F) ⟨?_,?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun P Q h ↦ Quotient.sound ((class_eq_iff P Q).mp h)
  · intro x
    obtain ⟨ι,c,hc,he⟩ := cech_surjective x
    exact ⟨Quotient.mk (iso X G F) ⟨(Datum.mk ι c).bundle F,hc⟩,he⟩

theorem remark_3_85_apply (P : Presented X G F) :
    remark_3_85 X G F (Quotient.mk (iso X G F) P) = cech P.space.atlas.cocycle P.flat := rfl

end FlatClass
end ANNS.ChapterII.Transition
