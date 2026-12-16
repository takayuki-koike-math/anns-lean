module

public import ANNS.ChapterII.LocalDRRealOrdinary
public import ANNS.ChapterII.SupportPullExt

/-! # ANNS II.3.65, II.3.73. Pass from the derived global section functor to the chosen Ext model of cohomology. -/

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


def extComparison (q : ℕ) : Comparison.Hs M q ≃+ D.Cohomology q :=
  (Underlying.via D.H0 e q).symm.trans (D.ordinary (D.resolution p) q).toAddEquiv

theorem ext_input (q : ℕ) (x : (H X q).obj D.H0) :
    extComparison D p e q (Underlying.via D.H0 e q x) =
      D.ordinary (D.resolution p) q x := by
  rw [extComparison,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  rfl

theorem ext_section (q : ℕ) (x : ((allSections X).rightDerived q).obj D.flat) :
    extComparison D p e q (Sheaf.H.map e.hom q ((AbelianSupports.toExt X q).hom.app D.flat x)) =
      ordinaryComparison D p q x := by
  let u := (AbelianSupports.ordinary_comparison (Coeff X) ⊤ q).app D.H0
  obtain ⟨y,rfl⟩ := ((ConcreteCategory.isIso_iff_bijective u.hom).mp inferInstance).2 x
  have he := AbelianSupports.ext_comparison (Coeff X) D.H0 q y
  refine (congrArg (fun t ↦ extComparison D p e q (Sheaf.H.map e.hom q t)) he).trans ?_
  exact (ext_input D p e q y).trans (ordinary_compare D p q y).symm

end ANNS.ChapterII.LocalDeRham.Realized
