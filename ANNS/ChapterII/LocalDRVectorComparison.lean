module

public import ANNS.ChapterII.ConstantModulesSupported
public import ANNS.ChapterII.LocalDRForget
public import ANNS.ChapterII.LocalDRFixed

/-! # ANNS II.3.65, II.3.73. Derived sections for sheaves of complex vector spaces and the comparison with the locally constant ring. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Vector

open FunctionRegularity SheafModules
open SheafModules.ConstantRing (complex complexEquivalence)

variable (M : TopCat.{0})

instance complexLocal :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology M) (complex M) :=
  ConstantRing.locallyInjective M _ _ _ Function.injective_id

abbrev sheaf (F : SheafOfModules.{0} (Coeff M)) := (complexEquivalence M).functor.obj F

abbrev ordinaryGroup := ConstantRing.H ℂ (⊤ : Opens M)

def ordinary (q : ℕ) :
    H M q ≅ (complexEquivalence M).functor ⋙ ordinaryGroup M q :=
  ConstantRing.comparison (complex M) ⊤ q

variable [T2Space M]

abbrev compactGroup := ConstantRing.withSupports ℂ (Supports.compact M)

def compact (q : ℕ) :
    Hc M q ≅ (complexEquivalence M).functor ⋙ compactGroup M q :=
  ConstantRing.supportedComparison (complex M) (Supports.compact M) q

abbrev forget (q : ℕ) : compactGroup M q ⟶ ordinaryGroup M q :=
  ConstantRing.discardH ℂ (Supports.compact M) q

theorem natural (q : ℕ) (F : SheafOfModules.{0} (Coeff M)) :
    (forgetSupport M q).app F ≫ (ordinary M q).hom.app F =
    (compact M q).hom.app F ≫ (forget M q).app (sheaf M F) := by
  have t := ConstantRing.discard_natural (complex M) (Supports.compact M) F q
  exact t

end ANNS.ChapterII.LocalDeRham.Vector
