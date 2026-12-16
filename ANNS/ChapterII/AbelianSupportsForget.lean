module

public import ANNS.ChapterII.AbelianSupportsExt
public import ANNS.ChapterII.AbelianSupportsBoundary
public import ANNS.ChapterII.AbelianSupportsMaps

/-! # ANNS II.3.66, II.3.69–73. Compatibility of forgetting supports with Ext for every sheaf of modules. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.AbelianSupports

universe u
open FunctionRegularity ConstantRing
open OrderedCech (AbSheaf)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69 OrderedCech.Comparison.enough
variable {X : TopCat.{u}} (Φ : Supports X)
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {F G : AbSheaf X}

variable (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

theorem ext_comparison (M : SheafOfModules.{u} R) (q : ℕ) (x : (Underlying.D R q).obj M) :
    (toExt X q).hom.app ((toTopSheaf R).obj M) ((ordinary_comparison R ⊤ q).hom.app M x) =
      Underlying.compare M q x := by
  refine Underlying.compare_unique (R := R) (fun L n y ↦
    (toExt X n).hom.app ((toTopSheaf R).obj L)
      ((ordinary_comparison R ⊤ n).hom.app L y)) ?_ ?_ M q x
  · intro L y
    have he := ConcreteCategory.congr_hom (ordinary_zero R ⊤ L) y
    rw [ext_zero]
    have hh := congrArg (Sheaf.H.equiv₀.{u} ((Underlying.forgetAb R).obj L)
      (isTerminalTop (α := Opens X))).symm he
    exact hh
  · intro C h n y
    have he := ConcreteCategory.congr_hom (ordinary_boundary R ⊤ h n) y
    exact (congrArg ((toExt X (n+1)).hom.app ((toTopSheaf R).obj C.X₁)) he).trans
      (ext_boundary (h.map_of_exact (toTopSheaf R)) n _)

def discardExt (q : ℕ) :
    H Φ q ⟶ Sheaf.functorH.{u} (Opens.grothendieckTopology X) q :=
  toOrdinary Φ q ≫ (toExt X q).hom

theorem ext_forget (M : SheafOfModules.{u} R) (q : ℕ) (x : (cohomologyWithSupports R Φ q).obj M) :
    (discardExt Φ q).app ((toTopSheaf R).obj M) ((supported_comparison Φ R q).hom.app M x) =
      Underlying.compare M q ((discardH R Φ q).app M x) := by
  have e := ConcreteCategory.congr_hom (comparison_forget R Φ M q) x
  exact (congrArg ((toExt X q).hom.app ((toTopSheaf R).obj M)) e.symm).trans
    (ext_comparison R M q _)

end ANNS.ChapterII.SheafModules.AbelianSupports
