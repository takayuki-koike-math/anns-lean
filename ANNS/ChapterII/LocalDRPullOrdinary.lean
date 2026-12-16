module

public import ANNS.ChapterII.LocalDRPullForms
public import ANNS.ChapterII.LocalDRRealOrdinary

/-! # ANNS II.3.65, II.3.73. Naturality of the ordinary derived comparison on abelian sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Diagram.Along

open FunctionRegularity SheafModules
open OrderedCech (AbSheaf)
open OrderedCech.Comparison
open OrderedCech.Comparison.BaseMap
open scoped ContDiff Manifold
open HomologicalComplex ResolutionCycles
attribute [local instance] OrderedCech.Comparison.enough ANNS.ChapterII.sections_additive lemma_3_69
attribute [local instance] BaseMap.additive BaseMap.left BaseMap.right

variable {E F : Type} {X Y : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [ChartedSpace E X] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [T2Space X] [T2Space Y] [SigmaCompactSpace X] [SigmaCompactSpace Y]
    {D : Diagram E X} {B : Diagram F Y} {f : Y ⟶ X}

variable (φ : Along f D B)


open Realized SheafModules.AbelianSupports
open NonnegativeCohomology

theorem ordinary_square :
    (ordinaryModel D).hom ≫ DerivedAcross.link (inv f) (ordinaryUnit f) φ.chain =
      appliedMap forgetℂ (concreteMap D.δ D.sq B.δ B.sq
        φ.onSections φ.comm_top) ≫ (ordinaryModel B).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro s
  exact (sec_unit f (φ.term n) ⊤ s).symm

theorem ordinary_natural (p : D.Primitives) (r : B.Primitives)
    (q : ℕ) (x : (AbelianSupports.ordinary ⊤ q).obj D.flat) :
    ordinaryComparison B r q (ordinaryPull f φ.coefficient q x) =
      φ.induced q (ordinaryComparison D p q x) :=
  Realized.natural (ordinaryResolution D p) (ordinaryResolution B r)
    D.sq B.sq (ordinaryModel D) (ordinaryModel B) (inv f)
    (ordinaryUnit f) _ φ.chain φ.onSections φ.comm_top
    φ.chain_aug (φ.ordinary_square) q x

end ANNS.ChapterII.LocalDeRham.Diagram.Along
