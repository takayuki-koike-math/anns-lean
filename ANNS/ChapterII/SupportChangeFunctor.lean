module

public import ANNS.ChapterII.AcyclicSupports
public import ANNS.ChapterII.DerivedChangeResolution
public import ANNS.ChapterII.SheafCohomology

/-! # ANNS II.3.68–73. Change of a family of supports and the map to ordinary cohomology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules

universe u
variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    {S T V : Supports X}

attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

def enlargeSupport (h : S.sets ⊆ T.sets) : gamma R S ⟶ gamma R T where
  app F := ModuleCat.ofHom (Submodule.inclusion (show supported R S F ≤ supported R T F from
    fun _ hs ↦ h hs))
  naturality := fun _ _ _ ↦ rfl

def discardSupport (S : Supports X) : gamma R S ⟶ SheafOfModules.evaluation R (op ⊤) where
  app F := ModuleCat.ofHom (supported R S F).subtype
  naturality := fun _ _ _ ↦ rfl

def enlargeH (h : S.sets ⊆ T.sets) (q : ℕ) :
    cohomologyWithSupports R S q ⟶ cohomologyWithSupports R T q :=
  NatTrans.rightDerived (enlargeSupport R h) q

def discardH (S : Supports X) (q : ℕ) :
    cohomologyWithSupports R S q ⟶ sheafCohomology X R ⊤ q :=
  NatTrans.rightDerived (discardSupport R S) q

theorem enlargeH_id (S : Supports X) (q : ℕ) :
    enlargeH R (S := S) (T := S) Set.Subset.rfl q = 𝟙 _ :=
  NatTrans.rightDerived_id (gamma R S) q

theorem enlargeH_comp (h : S.sets ⊆ T.sets) (k : T.sets ⊆ V.sets) (q : ℕ) :
    enlargeH R h q ≫ enlargeH R k q = enlargeH R (h.trans k) q :=
  (NatTrans.rightDerived_comp (enlargeSupport R h) (enlargeSupport R k) q).symm

theorem enlargeH_discard (h : S.sets ⊆ T.sets) (q : ℕ) :
    enlargeH R h q ≫ discardH R T q = discardH R S q :=
  (NatTrans.rightDerived_comp (enlargeSupport R h) (discardSupport R T) q).symm

theorem enlargeH_zero (h : S.sets ⊆ T.sets) (F : SheafOfModules R) :
    (enlargeH R h 0).app F ≫ (support_zero R T).hom.app F =
      (support_zero R S).hom.app F ≫ (enlargeSupport R h).app F :=
  DerivedChange.rightDerived_zero (enlargeSupport R h) F

theorem discardH_zero (S : Supports X) (F : SheafOfModules R) :
    (discardH R S 0).app F ≫ (sheafCohomology_zero X R ⊤).hom.app F =
      (support_zero R S).hom.app F ≫ (discardSupport R S).app F :=
  DerivedChange.rightDerived_zero (discardSupport R S) F

variable (P : ShortComplex (SheafOfModules.{u} R)) (hP : P.ShortExact)

theorem enlargeH_boundary (h : S.sets ⊆ T.sets) (q : ℕ) :
    derivedBoundary (gamma R S) hP q ≫ (enlargeH R h (q+1)).app P.X₁ =
      (enlargeH R h q).app P.X₃ ≫ derivedBoundary (gamma R T) hP q :=
  DerivedChange.derived (enlargeSupport R h) P hP q

theorem discardH_boundary (S : Supports X) (q : ℕ) :
    derivedBoundary (gamma R S) hP q ≫ (discardH R S (q+1)).app P.X₁ =
      (discardH R S q).app P.X₃ ≫ derivedBoundary (SheafOfModules.evaluation R (op ⊤)) hP q :=
  DerivedChange.derived (discardSupport R S) P hP q

end ANNS.ChapterII.SheafModules
