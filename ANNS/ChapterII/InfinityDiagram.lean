module

public import ANNS.ChapterII.LocalizationExtend
public import ANNS.ChapterII.OpenMVNatural
public import ANNS.ChapterII.LocalDRForget

/-! # ANNS II.3.72–73. The filtered colimit of the concrete cohomologies at infinity. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Diagram

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

open OpenDerived (evaluate intrinsic asComplex localModel wholeModel Computes resMap)
open CompactMV.Intrinsic.Elements (classOf)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
variable (D : Diagram E X) {F : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0}
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)


open CompactSequence (outside reverse)
set_option maxRecDepth 4096

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X] in
theorem openRestrict_refl (U : Opens X) (q : ℕ) (x : D.OpenCohomology U q) :
    D.openRestrict le_rfl q x = x := by
  obtain ⟨s,rfl⟩ := D.openClass_surjective U q x
  rw [openRestrict_class]
  exact congrArg _ (Subtype.ext ((D.P q).restriction_refl U s.val))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X] in
theorem openRestrict_comp (i : V ≤ U) (j : W ≤ V) (q : ℕ) (x : D.OpenCohomology U q) :
    D.openRestrict j q (D.openRestrict i q x) = D.openRestrict (j.trans i) q x := by
  obtain ⟨s,rfl⟩ := D.openClass_surjective U q x
  rw [openRestrict_class,openRestrict_class,openRestrict_class]
  exact congrArg _ (Subtype.ext ((D.P q).restriction_comp W V U j i s.val))

def endDiagram (q : ℕ) : Compacts X ⥤ ModuleCat.{0} ℂ where
  obj C := ModuleCat.of ℂ (D.OpenCohomology (outside C) q)
  map i := ModuleCat.ofHom (D.openRestrict (reverse i) q)
  map_id C := ConcreteCategory.hom_ext _ _ (D.openRestrict_refl (outside C) q)
  map_comp i j := ConcreteCategory.hom_ext _ _
    (fun x ↦ (D.openRestrict_comp (reverse i) (reverse j) q x).symm)

abbrev AtInfinity (q : ℕ) := colimit (D.endDiagram q)

abbrev endLeg (C : Compacts X) (q : ℕ) :
    D.OpenCohomology (outside C) q →ₗ[ℂ] D.AtInfinity q :=
  (colimit.ι (D.endDiagram q) C).hom

include k in
def diagramComparison (q : ℕ) :
    Localization.diagram (Coeff X) F q ⋙ toComplex X ≅ D.endDiagram q :=
  NatIso.ofComponents (fun C ↦ (D.localCompare k (outside C) q).toModuleIso)
    (fun i ↦ ConcreteCategory.hom_ext _ _ (D.local_restrict k (reverse i) q))

include k in
def endIso (q : ℕ) :
    (toComplex X).obj (Localization.atInfinity (Coeff X) F q) ≅ D.AtInfinity q :=
  preservesColimitIso (toComplex X) (Localization.diagram (Coeff X) F q) ≪≫
    colim.mapIso (D.diagramComparison k q)

theorem endIso_leg (C : Compacts X) (q : ℕ) :
    (toComplex X).map (Localization.leg (Coeff X) F C q) ≫ (D.endIso k q).hom =
      (D.localCompare k (outside C) q).toModuleIso.hom ≫ colimit.ι (D.endDiagram q) C := by
  rw [endIso,Iso.trans_hom,CategoryTheory.Functor.mapIso_hom,← Category.assoc,Localization.leg,
    ι_preservesColimitIso_hom,colimit.ι_map]
  rfl

end ANNS.ChapterII.LocalDeRham.Diagram
