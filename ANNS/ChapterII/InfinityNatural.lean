module

public import ANNS.ChapterII.InfinityMap

/-! # ANNS II.3.72–73. Naturality of the boundary for cochain maps, directly from compactly supported differentials. -/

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


def mapLift (q : ℕ) (y : D.AtInfinity q) (l : D.EndLift q y) :
    B.EndLift q (φ.endMap q y) where
  C := l.C
  s := ⟨φ.onOpen _ q l.s.val, (φ.comm_open _ q _).symm.trans
    ((congrArg (φ.onOpen _ (q+1)) l.s.property).trans (map_zero _))⟩
  b := φ.onSections q l.b
  z := ⟨φ.onCompact (q+1) l.z.val, (φ.comm_compact (q+1) _).symm.trans
    ((congrArg (φ.onCompact _ ) l.z.property).trans (map_zero _))⟩
  represents := (φ.endMap_leg l.C q (D.openClass _ q l.s)).symm.trans
    (congrArg (φ.endMap q) l.represents)
  extendsOn := ((φ.f q).natural _ _ le_top l.b).symm.trans
    (congrArg (φ.onOpen _ q) l.extendsOn)
  derivative := (congrArg (φ.onSections (q+1)) l.derivative).trans (φ.comm_top q _)

theorem endMap_boundary (q : ℕ) (y : D.AtInfinity q) :
    φ.inducedCompact (q+1) (D.endBoundary h q y) =
      B.endBoundary k q (φ.endMap q y) := by
  obtain ⟨l⟩ := D.endLift_exists q y
  rw [D.endBoundary_lift h q y l,B.endBoundary_lift k q _ (φ.mapLift q y l)]
  rfl

end ANNS.ChapterII.LocalDeRham.Diagram.Morphism
