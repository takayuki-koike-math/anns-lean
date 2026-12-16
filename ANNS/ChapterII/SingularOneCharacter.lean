module

public import ANNS.ChapterII.SingularOneTransport
public import ANNS.ChapterII.SingularOneSheaf
public import ANNS.ChapterI.MonoAbelian

/-! # ANNS II.3.85. For the given presentation, the two classifications are negatives in additive notation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Transition.FlatClass

open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
variable {X : TopCat.{0}}

variable {ι : Type} {G : Type} [CommGroup G] [TopologicalSpace G]
    (c : Cocycle ι X G) (h : c.IsFlat)


open ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

theorem transitionClass_sheaf :
    transitionClass c h = DegreeOne.comparison X (Additive G)
      (kappa (sheaf X G) 1 (full c) (cl (edges c h) (FlatClass.closed c h))) :=
  (transitionClass_cover c h).trans (DegreeOne.comparison_leg (full c) _).symm

theorem transitionClass_good {κ : Type} {U : κ → Opens X} (hu : iSup U = ⊤) (hg : Good U) :
    transitionClass c h = singularTransition c h hu hg := by
  rw [transitionClass_sheaf,DegreeOne.comparison_good hu hg]
  rfl

theorem transitionClass_iff {F : Type} [MulAction G F] [FaithfulSMul G F]
    (z : SingularCohomology X (Additive G) 1) :
    z = transitionClass c h ↔
      ∀ (x : X) (i : ι) (hi : x ∈ c.U i) (p : Path x x), (loopValue p (Additive G) z).toMul =
        (c.flatMonodromy (F := F) h i hi (Flat.classOf p))⁻¹ := by
  constructor
  · rintro rfl x i hi p
    exact monodromy c h (F := F) i hi p
  · intro e
    apply loopValue_ext
    intro x p
    obtain ⟨i,hi⟩ := c.cover x
    exact Additive.toMul.injective ((e x i hi p).trans
      (monodromy c h (F := F) i hi p).symm)

theorem character [PathConnectedSpace X] {F : Type} [MulAction G F] [FaithfulSMul G F]
    {x : X} (i : ι) (hi : x ∈ c.U i) (g : Pi1 X x) :
    (characterCohomology x G).symm (transitionClass c h) g =
      (c.flatMonodromy (F := F) h i hi (MulOpposite.op g))⁻¹ := by
  obtain ⟨p,rfl⟩ := Hurewicz.loop_surjective x g
  rw [character_loop]
  exact monodromy c h (F := F) i hi p

variable {F : Type} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
  [FaithfulSMul G F] [IsTopologicalGroup G] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X]

theorem remark_3_85_signed (x : X) (hs : SimpleNeighborhoods X) (P : Presented X G F) :
    transitionClass P.space.atlas.cocycle P.flat =
      -remark_7_32 x G F hs (Quotient.mk (iso X G F) P) := by
  apply (characterCohomology x G).symm.injective
  ext g
  obtain ⟨p,rfl⟩ := Hurewicz.loop_surjective x g
  rw [character_loop, character_loop, map_neg]
  have e := eval_remark_7_32 x G F hs P (loopClass p)
  rw [eval_loop] at e
  rw [e]
  exact monodromy _ P.flat (F := F) _ (P.space.atlas.cover x).choose_spec p

end ANNS.ChapterII.Transition.FlatClass
