module

public import ANNS.ChapterII.ThreeArcsQuotient
public import ANNS.ChapterII.AnnularPeriod
public import ANNS.ChapterII.SingularOneSheaf

/-! # ANNS Exercise II.3(iii), Appendix pp.888–889. Normalization on the positive loop for the actual sheaf and singular classes. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.ThreeArcs

open ANNS.AlgebraicTopology Topology TopologicalComparison Comparison
attribute [local instance] has_ext
open DegreeOne unitInterval
variable {G : Type} [AddCommGroup G]

def toSheaf (G : Type) [AddCommGroup G] : Hc (GX X G) V 1 ≃+ Hs (GX X G) 1 :=
  AddEquiv.ofBijective _ (kappa_one_bijective total (trivializing_of_good good) G)

def sheafPeriod (G : Type) [AddCommGroup G] : Hs (GX X G) 1 ≃+ G :=
  (toSheaf G).symm.trans (exercise_II_3_sum G)

theorem sheafPeriod_apply (z : Hs (GX X G) 1) :
    sheafPeriod G z = loopValue (X := X) (integerLoop 1) G (DegreeOne.comparison X G z) := by
  obtain ⟨x,rfl⟩ := (toSheaf G).surjective z
  rw [sheafPeriod,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  change _ = loopValue (X := X) (integerLoop 1) G
    (DegreeOne.comparison X G (kappa (GX X G) 1 total x))
  rw [comparison_leg,SingularEdge.toSingular_good total good]
  rfl

abbrev generatorClass : Hs (GX X ℤ) 1 := toSheaf ℤ (cls 0 0 1)

theorem period_generator : sheafPeriod ℤ generatorClass = 1 := by
  rw [generatorClass,sheafPeriod,AddEquiv.trans_apply,AddEquiv.symm_apply_apply,
    exercise_II_3_sum_apply,zero_add,zero_add]

open AnnularExponential

theorem loop_eq : integerLoop 1 = AnnularExponential.generator := Path.ext (funext Cell.once_apply)

abbrev innerMap : X ⟶ AnnularExponential.base := TopCat.ofHom inner
abbrev radialMap : AnnularExponential.base ⟶ X := TopCat.ofHom project

theorem annular_eq (x : ZH) : DegreeOne.comparison AnnularExponential.base ℤ x = annularComparison x :=
  let D := ballChoice (X := AnnularExponential.base) open_domain.isOpenEmbedding_subtypeVal
  comparison_good D.property.1 D.property.2 _

theorem inner_positive (x : ZH) :
    sheafPeriod ℤ (BaseMap.pullConstant innerMap ℤ 1 x) = positive x := by
  rw [sheafPeriod_apply,comparison_pull,loop_pull,loop_eq,annular_eq]
  let D := ballChoice (X := AnnularExponential.base) open_domain.isOpenEmbedding_subtypeVal
  exact loopValue_positive D.property.1 D.property.2 x

theorem inner_coordinate :
    BaseMap.pullConstant innerMap ℤ 1 (delta coordinate) = -generatorClass := by
  apply (sheafPeriod ℤ).injective
  rw [inner_positive,exercise_II_2_ii_boundary,map_neg,period_generator]

end ANNS.ChapterII.OrderedCech.ThreeArcs
