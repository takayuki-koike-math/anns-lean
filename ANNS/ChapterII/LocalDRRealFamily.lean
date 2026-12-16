module

public import ANNS.ChapterII.LocalDRRealSupported

/-! # ANNS II.3.65, II.3.73. Compute cohomology with supports for an isomorphic coefficient sheaf. -/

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



open OrderedCech
attribute [local instance] OrderedCech.has_ext
variable {M : AbSheaf X} (e : D.flat ≅ M)


variable (Φ : Supports X) (hΦ : Φ.Enlarges)

def familyComparison (q : ℕ) : (AbelianSupports.H Φ q).obj M ≃+ D.HsModel Φ q :=
  (AbelianSupports.via Φ D.H0 e q).symm.trans (D.supportComparison Φ hΦ (D.resolution p) q).toAddEquiv

theorem family_input (q : ℕ) (x : (Hs Φ q).obj D.H0) :
    familyComparison D p e Φ hΦ q (AbelianSupports.via Φ D.H0 e q x) =
      D.supportComparison Φ hΦ (D.resolution p) q x := by
  rw [familyComparison,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  rfl

theorem family_section (q : ℕ) (x : (AbelianSupports.H Φ q).obj D.flat) :
    familyComparison D p e Φ hΦ q ((AbelianSupports.H Φ q).map e.hom x) =
      supportedComparison D p Φ hΦ q x := by
  let u := (AbelianSupports.supported_comparison Φ (Coeff X) q).app D.H0
  obtain ⟨y,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective u.hom).mp inferInstance).2 x
  exact (family_input D p e Φ hΦ q y).trans (supported_compare D p Φ hΦ q y).symm

end ANNS.ChapterII.LocalDeRham.Realized
