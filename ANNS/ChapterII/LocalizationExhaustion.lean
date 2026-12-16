module

public import ANNS.ChapterII.LocalizationColimit
public import ANNS.ChapterII.CofinalIndexLimits
public import Mathlib.Topology.Compactness.SigmaCompact

/-! # ANNS II.3.71–72. A compact exhaustion suffices on both sides of the comparison. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.Localization

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X) (F : SheafOfModules.{u} R) {U V : Opens X}

open HomologicalComplex ResolutionCycles
open OpenDerived (evaluate intrinsic restrictGlobal asComplex out outGlobal global_out
  localIso coeffResolution)
open MayerVietoris (underlying)
open LocalSequence (off supportGroups)
open DerivedSquare (classIso)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

variable [T2Space X]
open CompactSequence (outside reverse limitGroup cohomologyDiagram)
open OpenDerived (restrict restrict_comp restrictGlobal_comp)

variable (K : CompactExhaustion X)

def exhaust : ℕ ⥤ Compacts X where
  obj n := ⟨K n,K.isCompact n⟩
  map f := homOfLE (K.subset (leOfHom f))

instance exhaust_final : (exhaust K).Final := by
  apply Functor.final_of_exists_of_isFiltered
  · intro C
    obtain ⟨n,hn⟩ := K.exists_superset_of_isCompact C.isCompact
    exact ⟨n,⟨homOfLE hn⟩⟩
  · intro i j f g
    exact ⟨j,𝟙 j,Subsingleton.elim _ _⟩

def atInfinityExhaustion (q : ℕ) :
    colimit (exhaust K ⋙ diagram R F q) ≅ atInfinity R F q :=
  Functor.Final.colimitIso (exhaust K) (diagram R F q)

theorem atInfinityExhaustion_leg (q n : ℕ) :
    colimit.ι (exhaust K ⋙ diagram R F q) n ≫ (atInfinityExhaustion R F K q).hom =
      leg R F ((exhaust K).obj n) q :=
  Functor.Final.ι_colimitIso_hom _ _ _

def compactExhaustionIso (q : ℕ) :
    colimit (exhaust K ⋙ compactDiagram R F q) ≅ (compactCohomology R q).obj F :=
  Functor.Final.colimitIso (exhaust K) (compactDiagram R F q) ≪≫ compactIso R F q

theorem compactExhaustionIso_leg (q n : ℕ) :
    colimit.ι (exhaust K ⋙ compactDiagram R F q) n ≫ (compactExhaustionIso R F K q).hom =
      toCompact R F ((exhaust K).obj n) q := by
  rw [compactExhaustionIso,Iso.trans_hom,← Category.assoc,Functor.Final.ι_colimitIso_hom]
  exact compactDesc_leg R F _ _

theorem exhaustion_boundary (q n : ℕ) :
    colimit.ι (exhaust K ⋙ diagram R F q) n ≫ (atInfinityExhaustion R F K q).hom ≫
        connecting R F q =
      boundary R (outside ((exhaust K).obj n)) F q ≫
        colimit.ι (exhaust K ⋙ compactDiagram R F (q+1)) n ≫ (compactExhaustionIso R F K (q+1)).hom := by
  rw [← Category.assoc,atInfinityExhaustion_leg,compactExhaustionIso_leg,leg_boundary]

end ANNS.ChapterII.SheafModules.Localization
