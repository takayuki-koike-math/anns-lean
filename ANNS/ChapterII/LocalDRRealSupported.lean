module

public import ANNS.ChapterII.LocalDRRealModel
public import ANNS.ChapterII.LocalDRPullTerms
public import ANNS.ChapterII.FamilyModel

/-! # ANNS II.3.65, II.3.73. Realization on an arbitrary enlarging family of supports. -/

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




variable (Φ : Supports X) (hΦ : Φ.Enlarges)

def supportSquare (Φ : Supports X) :
    gamma (Coeff X) Φ ⋙ toComplex X ⋙ forgetℂ ≅ toAb X ⋙ AbelianSupports.Γ Φ :=
  AbelianSupports.supported_sections Φ (Coeff X)

include p hΦ in
theorem supportedResolution :
    IsAcyclicResolution (AbelianSupports.Γ Φ) D.abComplex D.aug :=
  Realized.resolution (supportSquare Φ) (AbelianSupports.supported_acyclic Φ (Coeff X))
    (smooth_supported Φ hΦ (D := D) (D.resolution p))

def supportedModel :
    applied forgetℂ (complex (D.δs Φ) (D.sqs Φ)) ≅ applied (AbelianSupports.Γ Φ) D.abComplex :=
  model (supportSquare Φ) (D.sqs Φ) (D.supportModel Φ)

def supportedComparison (q : ℕ) :
    (AbelianSupports.H Φ q).obj D.flat ≃+ D.HsModel Φ q :=
  comparison (supportedResolution D p Φ hΦ) (D.sqs Φ) (supportedModel D Φ) q

theorem supported_compare (q : ℕ) (x : (Hs Φ q).obj D.H0) :
    supportedComparison D p Φ hΦ q
      ((AbelianSupports.supported_comparison Φ (Coeff X) q).hom.app D.H0 x) =
      D.supportComparison Φ hΦ (D.resolution p) q x :=
  compatible (supportSquare Φ) (AbelianSupports.supported_acyclic Φ (Coeff X))
    (smooth_supported Φ hΦ (D := D) (D.resolution p)) (D.sqs Φ) (D.supportModel Φ) q x

end ANNS.ChapterII.LocalDeRham.Realized
