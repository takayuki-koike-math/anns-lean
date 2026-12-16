module

public import ANNS.ChapterII.UnderlyingGlobal
public import ANNS.ChapterII.FirstCohomologyQuotient

/-! # ANNS II.3.61, II.3.66. The connecting class of an actual global section in the two definitions of cohomology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Underlying

universe u

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext enough
variable {X : TopCat.{u}} {F G : AbSheaf X} {n : ℕ}

open SheafModules
attribute [local instance] ANNS.ChapterII.sections_additive
variable {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {L M N : SheafOfModules.{u} R} {S T : ShortComplex (SheafOfModules.{u} R)}



abbrev globals (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :=
  SheafOfModules.evaluation.{u} R (op ⊤)

theorem compare_zero (x : (globals R).obj M) :
    compare M 0 ((globals R).toRightDerivedZero.app M x) =
      (Sheaf.H.equiv₀.{u} ((forgetAb R).obj M) (isTerminalTop (α := Opens X))).symm x := by
  let e := (sheafCohomology_zero X R ⊤).app M
  exact congrArg (Sheaf.H.equiv₀.{u} ((forgetAb R).obj M)
    (isTerminalTop (α := Opens X))).symm
    (show e.hom (e.inv x) = x from e.toLinearEquiv.apply_symm_apply x)

theorem compare_connectingZero (h : S.ShortExact) (x : (globals R).obj S.X₃) :
    compare S.X₁ 1 (connectingZero (globals R) h x) =
      connectingS (forgetExact h) 0
        ((Sheaf.H.equiv₀.{u} ((forgetAb R).obj S.X₃) (isTerminalTop (α := Opens X))).symm x) := by
  exact (compare_δ h 0 ((globals R).toRightDerivedZero.app S.X₃ x)).trans
    (congrArg (δ' h 0) (compare_zero x))

end ANNS.ChapterII.Underlying
