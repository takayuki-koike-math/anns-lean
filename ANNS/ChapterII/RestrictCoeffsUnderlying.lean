module

public import ANNS.ChapterII.RestrictCoeffsSupports

/-! # ANNS II.3.66, II.3.69–73. The comparison with additive sheaves is unchanged by restriction of scalars. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.Restriction

universe u
variable {X : TopCat.{u}} {R S T : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (α : R ⟶ S) (Φ : Supports X)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
attribute [local instance] left right

open OrderedCech
attribute [local instance] OrderedCech.has_ext

theorem compare_zero (Y : SheafOfModules.{u} S) (x : (Underlying.D S 0).obj Y) :
    Underlying.compare Y 0 x =
      (Sheaf.H.equiv₀.{u} ((Underlying.forgetAb S).obj Y)
        (isTerminalTop (α := Opens X))).symm ((sheafCohomology_zero X S ⊤).hom.app Y x) :=
  rfl

theorem underlying (M : SheafOfModules.{u} S) (q : ℕ) (x : (Underlying.D S q).obj M) :
    Underlying.compare ((change α).obj M) q ((ordinary α ⊤ q).hom.app M x) =
      Underlying.compare M q x := by
  refine Underlying.compare_unique (R := S) (fun L n y ↦
    Underlying.compare ((change α).obj L) n ((ordinary α ⊤ n).hom.app L y)) ?_ ?_ M q x
  · intro L y
    have he := ConcreteCategory.congr_hom (ordinary_zero α ⊤ L) y
    change Underlying.compare ((change α).obj L) 0 ((ordinary α ⊤ 0).hom.app L y) =
      Underlying.compare L 0 y
    rw [compare_zero,compare_zero]
    have hh := congrArg (Sheaf.H.equiv₀.{u} ((Underlying.forgetAb S).obj L)
      (isTerminalTop (α := Opens X))).symm he
    exact hh
  · intro C h n y
    have he := ConcreteCategory.congr_hom (ordinary_boundary α ⊤ h n) y
    exact (congrArg (Underlying.compare ((change α).obj C.X₁) (n+1)) he).trans
      (Underlying.compare_δ (h.map_of_exact (change α)) n _)

theorem cech [T2Space X] [ParacompactSpace X] (M : SheafOfModules.{u} S) (q : ℕ)
    (z : Comparison.Global ((Underlying.forgetAb S).obj M) q) :
    (ordinary α ⊤ q).hom.app M (Underlying.cech M q z) =
      Underlying.cech ((change α).obj M) q z := by
  apply (Underlying.compare ((change α).obj M) q).injective
  rw [underlying,Underlying.cech_apply,Underlying.cech_apply]
  rfl

end ANNS.ChapterII.SheafModules.Restriction
