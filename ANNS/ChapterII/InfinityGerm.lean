module

public import ANNS.ChapterII.InfinityDiagram

/-! # ANNS II.3.72–73. Identifying concrete germs and restriction to infinity. -/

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

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [SigmaCompactSpace X] in
theorem endLeg_comp {C L : Compacts X} (i : C ⟶ L) (q : ℕ)
    (x : D.OpenCohomology (outside C) q) :
    D.endLeg L q (D.openRestrict (reverse i) q x) = D.endLeg C q x :=
  ConcreteCategory.congr_hom (colimit.w (D.endDiagram q) i) x

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [SigmaCompactSpace X] in
theorem endLeg_eq (q : ℕ) (C L : Compacts X)
    (s : D.OpenCohomology (outside C) q) (t : D.OpenCohomology (outside L) q) :
    D.endLeg C q s = D.endLeg L q t ↔
      ∃ (K : Compacts X) (i : C ⟶ K) (j : L ⟶ K),
        D.openRestrict (reverse i) q s = D.openRestrict (reverse j) q t := by
  constructor
  · intro h
    exact Concrete.colimit_exists_of_rep_eq.{0,0,0} (D.endDiagram q) _ _ h
  · rintro ⟨K,i,j,h⟩
    rw [← D.endLeg_comp i,← D.endLeg_comp j,h]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [SigmaCompactSpace X] in
theorem endLeg_surj (q : ℕ) (x : D.AtInfinity q) :
    ∃ (C : Compacts X) (s : D.OpenCycles (outside C) q),
      D.endLeg C q (D.openClass _ q s) = x := by
  obtain ⟨C,y,rfl⟩ := Concrete.colimit_exists_rep (D.endDiagram q) x
  obtain ⟨s,rfl⟩ := D.openClass_surjective (outside C) q y
  exact ⟨C,s,rfl⟩

def germ (q : ℕ) : D.Cohomology q →ₗ[ℂ] D.AtInfinity q :=
  (D.endLeg ⊥ q).comp (D.openRestrict le_top q)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [SigmaCompactSpace X] in
theorem germ_eq (C : Compacts X) (q : ℕ) (x : D.Cohomology q) :
    D.germ q x = D.endLeg C q (D.openRestrict le_top q x) := by
  change D.OpenCohomology ⊤ q at x
  rw [germ,LinearMap.comp_apply,
    ← D.endLeg_comp (homOfLE (bot_le : (⊥ : Compacts X) ≤ C))]
  exact congrArg (D.endLeg C q) (D.openRestrict_comp le_top
    (reverse (homOfLE (bot_le : (⊥ : Compacts X) ≤ C))) q x)

abbrev EndH (F : SheafOfModules.{0} (Coeff X)) (q : ℕ) :=
  (toComplex X).obj (Localization.atInfinity (Coeff X) F q)

abbrev toEnd (q : ℕ) : (H X q).obj F →ₗ[ℂ] EndH F q :=
  ((toComplex X).map (Localization.restrictionAtInfinity (Coeff X) F q)).hom

include k in
def endCompare (q : ℕ) : EndH F q ≃ₗ[ℂ] D.AtInfinity q :=
  (D.endIso k q).toLinearEquiv

theorem germ_compare (q : ℕ) (x : (H X q).obj F) :
    D.endCompare k q (toEnd q x) = D.germ q (D.ordinary k q x) := by
  rw [germ_eq D ⊥,← D.global_restrict]
  exact ConcreteCategory.congr_hom (D.endIso_leg k ⊥ q) (globalRes (outside ⊥) q x)

end ANNS.ChapterII.LocalDeRham.Diagram
