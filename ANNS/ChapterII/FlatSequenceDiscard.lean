module

public import ANNS.ChapterII.FlatSequenceExactness
public import ANNS.ChapterII.DerivedChangeBoundary

/-! # ANNS II.3.47, II.3.65, II.3.73, II.3.80, II.3.83. The map from supported cohomology to Ext commutes with the connecting morphism. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open SheafModules SheafModules.AbelianSupports OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext enough ANNS.ChapterII.sections_additive lemma_3_69

universe u
variable {X : TopCat.{u}} (Φ : Supports X) {S : ShortComplex (AbSheaf X)}

theorem discard_boundary (h : S.ShortExact) (q : ℕ) (z : (AbelianSupports.H Φ q).obj S.X₃) :
    (discardExt Φ (q+1)).app S.X₁ (derivedBoundary (AbelianSupports.Γ Φ) h q z) =
      connectingS h q ((discardExt Φ q).app S.X₃ z) := by
  have e := ConcreteCategory.congr_hom (DerivedChange.derived (discard Φ) S h q) z
  exact (congrArg ((toExt X (q+1)).hom.app S.X₁) e).trans (ext_boundary h q _)

end ANNS.ChapterII.LocalDeRham.LinearPull
