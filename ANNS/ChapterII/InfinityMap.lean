module

public import ANNS.ChapterII.InfinityCriteria
public import ANNS.ChapterII.OpenMVMap

/-! # ANNS II.3.72–73. The induced morphism at infinity is functorial on representatives. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Diagram.Morphism

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

open OpenDerived (evaluate intrinsic asComplex localModel wholeModel Computes resMap)
open CompactMV.Intrinsic.Elements (classOf)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
set_option maxRecDepth 4096
variable {D B : Diagram E X} (φ : D.Morphism B)
    {F G : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0} {b : G ⟶ B.K.X 0}
    (h : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) B.K b)

open CompactSequence (outside reverse)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X] in
theorem inducedOpen_restrict (i : V ≤ U) (q : ℕ) (x : D.OpenCohomology U q) :
    φ.inducedOpen V q (D.openRestrict i q x) = B.openRestrict i q (φ.inducedOpen U q x) := by
  obtain ⟨s,rfl⟩ := D.openClass_surjective U q x
  rw [D.openRestrict_class]
  apply congrArg (B.openClass V q)
  exact Subtype.ext ((φ.f q).natural V U i s.val)

def endDiagramMap (q : ℕ) : D.endDiagram q ⟶ B.endDiagram q where
  app C := ModuleCat.ofHom (φ.inducedOpen (outside C) q)
  naturality _ _ i := ConcreteCategory.hom_ext _ _ (φ.inducedOpen_restrict (reverse i) q)

def endMap (q : ℕ) : D.AtInfinity q →ₗ[ℂ] B.AtInfinity q :=
  (colim.map (φ.endDiagramMap q)).hom

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [SigmaCompactSpace X] in
theorem endMap_leg (C : Compacts X) (q : ℕ) (x : D.OpenCohomology (outside C) q) :
    φ.endMap q (D.endLeg C q x) = B.endLeg C q (φ.inducedOpen (outside C) q x) :=
  ConcreteCategory.congr_hom (colimit.ι_map (φ.endDiagramMap q) C) x

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [SigmaCompactSpace X] in
theorem endMap_germ (q : ℕ) (x : D.Cohomology q) :
    φ.endMap q (D.germ q x) = B.germ q (φ.induced q x) := by
  rw [D.germ_eq ⊥,B.germ_eq ⊥,endMap_leg,inducedOpen_restrict]
  rfl

end ANNS.ChapterII.LocalDeRham.Diagram.Morphism
