module

public import ANNS.ChapterII.SupportChangeFunctor

/-! # ANNS II.3.68–73. A full family of supports gives ordinary cohomology, naturally. -/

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

variable (S : Supports X)

theorem discardSupport_iso (h : Set.univ ∈ S.sets) :
    IsIso (discardSupport R S) := by
  have app (F : SheafOfModules R) : IsIso ((discardSupport R S).app F) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨fun _ _ e ↦ Subtype.ext e,fun x ↦ ?_⟩
    let s : Sec R F ⊤ := x
    have hs : s ∈ supported R S F := S.smaller h (Set.subset_univ _) (supp_closed R s)
    exact ⟨(⟨s,hs⟩ : supported R S F),rfl⟩
  exact NatIso.isIso_of_isIso_app _

/-- Trivialize the support condition before applying right derived functors. -/
def discardIso (h : Set.univ ∈ S.sets) (q : ℕ) :
    cohomologyWithSupports R S q ≅ sheafCohomology X R ⊤ q :=
  letI := discardSupport_iso R S h
  { hom := discardH R S q
    inv := NatTrans.rightDerived (inv (discardSupport R S)) q
    hom_inv_id := by
      unfold discardH
      rw [← NatTrans.rightDerived_comp,IsIso.hom_inv_id,NatTrans.rightDerived_id]
      rfl
    inv_hom_id := by
      unfold discardH
      rw [← NatTrans.rightDerived_comp,IsIso.inv_hom_id,NatTrans.rightDerived_id]
      rfl }

def allSupportsIso (q : ℕ) :
    localCohomology R (Set.univ : Set X) q ≅ sheafCohomology X R ⊤ q :=
  discardIso R (Supports.inSet (Set.univ : Set X)) ⟨isClosed_univ,Set.Subset.rfl⟩ q

variable [T2Space X] [CompactSpace X]

def compactToOrdinary (q : ℕ) :
    compactCohomology R q ≅ sheafCohomology X R ⊤ q :=
  discardIso R (Supports.compact X) isCompact_univ q

theorem compactToOrdinary_hom (q : ℕ) :
    (compactToOrdinary R q).hom = discardH R (Supports.compact X) q := rfl

theorem compactToOrdinary_apply (F : SheafOfModules R) (s : supported R (Supports.compact X) F) :
    (sheafCohomology_zero X R ⊤).hom.app F
      ((compactToOrdinary R 0).hom.app F ((support_zero R (Supports.compact X)).inv.app F s)) =
        s.val := by
  rw [← ConcreteCategory.comp_apply,compactToOrdinary_hom,discardH_zero,
      ← ConcreteCategory.comp_apply,← Category.assoc,Iso.inv_hom_id_app,Category.id_comp]
  rfl

end ANNS.ChapterII.SheafModules
