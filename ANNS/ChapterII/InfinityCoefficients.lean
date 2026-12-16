module

public import ANNS.ChapterII.InfinityNatural

/-! # ANNS II.3.72–73. The comparison with derived cohomology at infinity is natural in the coefficient sheaf. -/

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


theorem endCompare_leg (C : Compacts X) (q : ℕ) (x : (OpenH (outside C) q).obj F) :
    D.endCompare h q (Localization.leg (Coeff X) F C q x) =
      D.endLeg C q (D.localCompare h (outside C) q x) :=
  ConcreteCategory.congr_hom (D.endIso_leg h C q) x

theorem endMap_induced (e : F ⟶ G) (he : a ≫ φ.map.f 0 = e ≫ b) (q : ℕ) (x : EndH F q) :
    B.endCompare k q (Localization.limitMap (Coeff X) e q x) =
      φ.endMap q (D.endCompare h q x) := by
  obtain ⟨C,y,rfl⟩ := Localization.representative (Coeff X) F q x
  have u := ConcreteCategory.congr_hom (Localization.leg_map (Coeff X) e C q) y
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at u
  rw [u,endCompare_leg,endCompare_leg,endMap_leg]
  exact congrArg (B.endLeg C q) (φ.local_induced h k e he (outside C) q y)

theorem endMap_same {b : F ⟶ B.K.X 0}
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) B.K b)
    (he : a ≫ φ.map.f 0 = b) (q : ℕ) (x : EndH F q) :
    B.endCompare k q x = φ.endMap q (D.endCompare h q x) := by
  obtain ⟨C,y,rfl⟩ := Localization.representative (Coeff X) F q x
  rw [endCompare_leg,endCompare_leg,endMap_leg]
  exact congrArg (B.endLeg C q) (φ.local_same h k he (outside C) q y)

end ANNS.ChapterII.LocalDeRham.Diagram.Morphism
