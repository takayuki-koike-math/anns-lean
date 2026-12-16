module

public import ANNS.ChapterII.IntrinsicCommutation
public import ANNS.ChapterII.DerivedSquareUnique

/-! # ANNS II.3.74. Characterize zero extension by sections and boundaries. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.CompactMV.Intrinsic

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X)

open MayerVietoris (res underlying)
open HomologicalComplex
variable [T2Space X]

variable (F : SheafOfModules.{u} R) {U V T : Opens X}

theorem localBoundary_epi {C : ShortComplex (SheafOfModules.{u} R)}
    (hC : C.ShortExact) [Injective C.X₂] (q : ℕ) :
    Epi (localBoundary R W hC q) := by
  have : Epi (derivedBoundary (compactSections R W) (hC.map_of_exact (onOpen R W)) q) :=
    (proposition_3_47_iii (compactSections R W) (hC.map_of_exact (onOpen R W)) q).2.2.epi
      (acyclic R W C.X₂ inferInstance (q+1) (Nat.succ_pos q))
  exact (restrictScalars R W).map_epi _

theorem extension_unique (i : U ≤ V)
    (m : ∀ (G : SheafOfModules.{u} R) q, (localModules R U q).obj G ⟶ (localModules R V q).obj G)
    (m₀ : ∀ G, m G 0 ≫ (localZero R V).hom.app G =
      (localZero R U).hom.app G ≫ (extendSections R i).app G)
    (mδ : ∀ {C : ShortComplex (SheafOfModules.{u} R)} (h : C.ShortExact) [Injective C.X₂] (q : ℕ),
      localBoundary R U h q ≫ m C.X₁ (q+1) = m C.X₃ q ≫ localBoundary R V h q)
    (q : ℕ) : m F q = (extension R i q).app F := by
  induction q generalizing F with
  | zero => rw [← cancel_mono ((localZero R V).hom.app F),m₀,extension_zero]
  | succ q ih =>
    have hi : Injective (LerayFive.presentation F).X₂ := inferInstanceAs (Injective (Injective.under F))
    have he := localBoundary_epi R U (LerayFive.short F) q
    exact (cancel_epi (localBoundary R U (LerayFive.short F) q)).mp
      ((mδ (LerayFive.short F) q).trans (by
        rw [ih]
        exact (extension_boundary R (LerayFive.short F) i q).symm))

theorem extensionTop_unique
    (m : ∀ (G : SheafOfModules.{u} R) q, (localModules R W q).obj G ⟶ (compactCohomology R q).obj G)
    (m₀ : ∀ G, m G 0 ≫ (support_zero R (Supports.compact X)).hom.app G =
      (localZero R W).hom.app G ≫ (extendSectionsTop R W).app G)
    (mδ : ∀ {C : ShortComplex (SheafOfModules.{u} R)} (h : C.ShortExact) [Injective C.X₂] (q : ℕ),
      localBoundary R W h q ≫ m C.X₁ (q+1) =
        m C.X₃ q ≫ derivedBoundary (gamma R (Supports.compact X)) h q)
    (q : ℕ) : m F q = (extensionTop R W q).app F := by
  induction q generalizing F with
  | zero => rw [← cancel_mono ((support_zero R (Supports.compact X)).hom.app F),m₀,extensionTop_zero]
  | succ q ih =>
    have hi : Injective (LerayFive.presentation F).X₂ := inferInstanceAs (Injective (Injective.under F))
    have he := localBoundary_epi R W (LerayFive.short F) q
    exact (cancel_epi (localBoundary R W (LerayFive.short F) q)).mp
      ((mδ (LerayFive.short F) q).trans (by
        rw [ih]
        exact (extensionTop_boundary R W (LerayFive.short F) q).symm))

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
