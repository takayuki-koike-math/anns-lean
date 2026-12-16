module

public import ANNS.ChapterII.LocalDRPullForms
public import ANNS.ChapterII.LocalDRRealSupported

/-! # ANNS II.3.65, II.3.73. Naturality of the supported derived comparison on abelian sheaves. -/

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
variable {Φ : Supports X} {Ψ : Supports Y} (h : Pulls f Φ Ψ)

theorem supported_square :
    (supportedModel D Φ).hom ≫ DerivedAcross.link (inv f) (supportedUnit f h) φ.chain =
      appliedMap forgetℂ (concreteMap (D.δs Φ) (D.sqs Φ) (B.δs Ψ) (B.sqs Ψ)
        (φ.onSupport h) (φ.comm_support h)) ≫ (supportedModel B Ψ).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro s
  exact injective Ψ (B.abComplex.X n) (sec_unit f (φ.term n) ⊤ s.val).symm

theorem supported_natural (p : D.Primitives) (r : B.Primitives) (hΦ : Φ.Enlarges) (hΨ : Ψ.Enlarges)
    (q : ℕ) (x : (AbelianSupports.H Φ q).obj D.flat) :
    supportedComparison B r Ψ hΨ q (supportedPull f h φ.coefficient q x) =
      φ.inducedSupport h q (supportedComparison D p Φ hΦ q x) :=
  Realized.natural (supportedResolution D p Φ hΦ) (supportedResolution B r Ψ hΨ)
    (D.sqs Φ) (B.sqs Ψ) (supportedModel D Φ) (supportedModel B Ψ) (inv f)
    (supportedUnit f h) _ φ.chain (φ.onSupport h) (φ.comm_support h)
    φ.chain_aug (φ.supported_square h) q x

end ANNS.ChapterII.LocalDeRham.Diagram.Along
