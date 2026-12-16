module

public import ANNS.ChapterII.LocalDRRealModel
public import ANNS.ChapterII.LocalDRPullTerms

/-! # ANNS II.3.65, II.3.73. Direct comparison over the sheaf of abelian groups, in ordinary cohomology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Realized

open FunctionRegularity SheafModules
open OrderedCech (AbSheaf)
open NonnegativeCohomology
open Diagram
open scoped ContDiff Manifold
open HomologicalComplex ResolutionCycles
attribute [local instance] OrderedCech.Comparison.enough ANNS.ChapterII.sections_additive lemma_3_69

variable {E F : Type} {X Y : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [ChartedSpace E X] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [T2Space X] [T2Space Y] [SigmaCompactSpace X] [SigmaCompactSpace Y]
    (D : Diagram E X) (p : D.Primitives)




abbrev allSections (X : TopCat.{0}) := AbelianSupports.evaluate (⊤ : Opens X)

def ordinarySquare (X : TopCat.{0}) :
    Γ X ⋙ toComplex X ⋙ forgetℂ ≅ toAb X ⋙ allSections X :=
  AbelianSupports.ordinary_sections (Coeff X) ⊤

include p in
theorem ordinaryResolution : IsAcyclicResolution (allSections X) D.abComplex D.aug :=
  Realized.resolution (ordinarySquare X) (AbelianSupports.ordinary_acyclic (Coeff X) ⊤)
    (smooth_term_acyclic 𝓘(ℝ,E) X ⊤ (D.resolution p))

def ordinaryModel :
    applied forgetℂ (complex D.δ D.sq) ≅ applied (allSections X) D.abComplex :=
  model (ordinarySquare X) D.sq D.globalModel

def ordinaryComparison (q : ℕ) :
    ((allSections X).rightDerived q).obj D.flat ≃+ D.Cohomology q :=
  comparison (ordinaryResolution D p) D.sq (ordinaryModel D) q

theorem ordinary_compare (q : ℕ) (x : (H X q).obj D.H0) :
    ordinaryComparison D p q
      ((AbelianSupports.ordinary_comparison (Coeff X) ⊤ q).hom.app D.H0 x) =
      D.ordinary (D.resolution p) q x :=
  compatible (ordinarySquare X) (AbelianSupports.ordinary_acyclic (Coeff X) ⊤)
    (smooth_term_acyclic 𝓘(ℝ,E) X ⊤ (D.resolution p)) D.sq D.globalModel q x

end ANNS.ChapterII.LocalDeRham.Realized
