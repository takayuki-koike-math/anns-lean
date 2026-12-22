module

public import ANNS.ChapterIII.ResolutionSections

/-! # ANNS III.2.116. The change to the actual sheaf of complex vector spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterIII.VectorResolution

open ANNS.ChapterII ANNS.ChapterII.LocalDeRham ANNS.ChapterII.FunctionRegularity ANNS.ChapterII.SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]


variable (D : Diagram E X)

attribute [local instance] ANNS.ChapterII.sections_additive


variable (S : TopCat.Sheaf (ModuleCat.{0} ℂ) X) (α : S ≅ source D) (q : ℕ)

open LocalDeRham.Vector

def ordinaryIso : (H X q).obj D.H0 ≅ (ordinaryGroup X q).obj S :=
  (ordinary X q).app D.H0 ≪≫ (ordinaryGroup X q).mapIso α.symm

def supportIso : (Hc X q).obj D.H0 ≅ (compactGroup X q).obj S :=
  (compact X q).app D.H0 ≪≫ (compactGroup X q).mapIso α.symm

theorem change :
    (forgetSupport X q).app D.H0 ≫ (ordinaryIso D S α q).hom =
      (supportIso D S α q).hom ≫ (LocalDeRham.Vector.forget X q).app S := by
  change _ ≫ ((ordinary X q).hom.app D.H0 ≫ (ordinaryGroup X q).map α.inv) =
    ((compact X q).hom.app D.H0 ≫ (compactGroup X q).map α.inv) ≫ _
  rw [← Category.assoc,LocalDeRham.Vector.natural,Category.assoc,Category.assoc,
    (LocalDeRham.Vector.forget X q).naturality α.inv]

theorem change_apply (x : (Hc X q).obj D.H0) :
    (ordinaryIso D S α q).toLinearEquiv ((forgetSupport X q).app D.H0 x) =
      (LocalDeRham.Vector.forget X q).app S ((supportIso D S α q).toLinearEquiv x) :=
  ConcreteCategory.congr_hom (change D S α q) x

end ANNS.ChapterIII.VectorResolution
