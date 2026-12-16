module

public import ANNS.ChapterII.LocalDRRealReindex
public import ANNS.ChapterII.LocalDRRealFamily
public import ANNS.ChapterII.LocalDRRealExt

/-! # ANNS II.3.65, II.3.73. Ordinary and supported classes under a change of coefficient sheaf. -/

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

theorem ext_reindex (q : ℕ) (x : ((allSections X).rightDerived q).obj M) :
    extComparison D p e q ((AbelianSupports.toExt X q).hom.app M x) =
      comparison (reindex (ordinaryResolution D p) e) D.sq (ordinaryModel D) q x := by
  let H := (allSections X).rightDerived q
  obtain ⟨z,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective (H.map e.hom)).mp inferInstance).2 x
  have h : (AbelianSupports.toExt X q).hom.app M (H.map e.hom z) =
      Sheaf.H.map e.hom q ((AbelianSupports.toExt X q).hom.app D.flat z) :=
    ConcreteCategory.congr_hom ((AbelianSupports.toExt X q).hom.naturality e.hom) z
  rw [h,ext_section]
  exact (reindex_comparison (ordinaryResolution D p) D.sq (ordinaryModel D) e q z).symm

theorem family_reindex (Φ : Supports X) (hΦ : Φ.Enlarges) (q : ℕ)
    (x : (AbelianSupports.H Φ q).obj M) :
    familyComparison D p e Φ hΦ q x =
      comparison (reindex (supportedResolution D p Φ hΦ) e) (D.sqs Φ) (supportedModel D Φ) q x := by
  let H := AbelianSupports.H Φ q
  obtain ⟨z,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective (H.map e.hom)).mp inferInstance).2 x
  rw [family_section]
  exact (reindex_comparison (supportedResolution D p Φ hΦ) (D.sqs Φ) (supportedModel D Φ) e q z).symm

end ANNS.ChapterII.LocalDeRham.Realized
