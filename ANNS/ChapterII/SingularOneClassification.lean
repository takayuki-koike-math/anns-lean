module

public import ANNS.ChapterII.SingularOneBundles

/-! # ANNS II.3.85. Ordinary singular classification and its range without a connectedness hypothesis. -/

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

variable {G F : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [FaithfulSMul G F]

open ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

variable [LocallyPathConnectedSpace X]

abbrev BundleClasses (X : TopCat.{0}) [LocallyPathConnectedSpace X] (G F : Type)
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [FaithfulSMul G F] :=
  Quotient (equivalence (X := X) (G := G) (F := F))

def presented (P : Presented X G F) : BundleClasses X G F := Quotient.mk _ P

def remark_3_85_periods (X : TopCat.{0}) [LocallyPathConnectedSpace X] (G F : Type)
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [FaithfulSMul G F] :
    BundleClasses X G F ≃ smallClasses X (Additive G) :=
  (remark_3_85_global X G F).trans (DegreeOne.globalEquiv X (Additive G)).toEquiv

theorem remark_3_85_periods_apply (P : Presented X G F) :
    (remark_3_85_periods X G F (presented P)).val = singular P := rfl

theorem exists_flat_iff (F : Type) [TopologicalSpace F] [MulAction G F]
    [ContinuousSMul G F] [FaithfulSMul G F] (z : SingularCohomology X (Additive G) 1) :
    (∃ P : Presented X G F, singular P = z) ↔ LocallyZero z := by
  constructor
  · rintro ⟨P,rfl⟩
    exact global_local (transition P)
  · intro hz
    obtain ⟨L,e⟩ := (remark_3_85_periods X G F).surjective
      ⟨z,(mem_smallClasses z).mpr hz⟩
    obtain ⟨P,rfl⟩ := Quotient.exists_rep L
    exact ⟨P,congrArg Subtype.val e⟩

def remark_3_85_simple (hs : SimpleNeighborhoods X) (G F : Type)
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [FaithfulSMul G F] :
    BundleClasses X G F ≃ SingularCohomology X (Additive G) 1 :=
  (remark_3_85_global X G F).trans (Equiv.ofBijective _
    (DegreeOne.global_bijective_of_simple hs (Additive G)))

theorem remark_3_85_simple_apply (hs : SimpleNeighborhoods X) (P : Presented X G F) :
    remark_3_85_simple hs G F (presented P) = singular P := rfl

theorem remark_3_85_inverse_character [PathConnectedSpace X]
    (x : X) (hs : SimpleNeighborhoods X) (P : Presented X G F) :
    remark_3_85_simple hs G F (presented P) =
      -remark_7_32 x G F hs (Quotient.mk (iso X G F) P) :=
  remark_3_85_signed x hs P

theorem remark_3_85_triangulated {ι : Type} (T : Triangulation X ι) (P : Presented X G F) :
    proposition_3_81 T (Additive G) 1 (remark_3_85_global X G F (presented P)) =
      singular P :=
  SingularEdge.triangulated T (Additive G) 1 (transition P)

end ANNS.ChapterII.Transition.FlatClass
