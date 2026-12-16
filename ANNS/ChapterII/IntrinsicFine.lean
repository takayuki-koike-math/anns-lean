module

public import ANNS.ChapterII.IntrinsicModuleSequence
public import ANNS.ChapterII.SupportChangeFine

/-! # ANNS II.3.74. Comparison with a fine resolution on the ambient space. -/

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

open MayerVietoris (signed signed_map resolution_flabby)
open ResolutionCycles ResolutionSign
attribute [local instance] lemma_3_69
variable {F : SheafOfModules.{u} R} {U V T : Opens X}
    {K L : CochainComplex (SheafOfModules.{u} R) ℕ} {a : F ⟶ K.X 0}
    [LocallyCompactSpace X] [ParacompactSpace X]
    (k : FineResolution R a)

/-- The complex of actual compact sections on the subspace.
Only the ambient space will be required to be paracompact. -/
abbrev localComplex (K : CochainComplex (SheafOfModules.{u} R) ℕ) :=
  applied (localFunctor R W) K

def complexes (K : CochainComplex (SheafOfModules.{u} R) ℕ) :
    supportedModule R K W ≅ localComplex R W K :=
  (NatIso.mapHomologicalComplex (restrictIso R W) _).app K

def ambientFine (k : FineResolution R a) (W : Opens X) (q : ℕ) :
    (cohomologyWithSupports R (withinOpen W) q).obj F ≅ (supportedModule R K W).homology q :=
  canonical _ (acyclic_on R k W) q

def localFine (k : FineResolution R a) (W : Opens X) (q : ℕ) :
    (localModules R W q).obj F ≅ (localComplex R W K).homology q :=
  ((modules R W q).app F).symm ≪≫ ambientFine R k W q ≪≫
    homologyMapIso (complexes R W K) q

def wholeFine (k : FineResolution R a) (q : ℕ) :
    (compactCohomology R q).obj F ≅ (applied (gamma R (Supports.compact X)) K).homology q :=
  canonical _ (show IsAcyclicResolution (gamma R (Supports.compact X)) K a from
    ⟨k.mono,k.first,k.exact,fun i ↦ proposition_3_70_fine R _ Supports.compact_enlarges
      (k.fine i)⟩) q

theorem ambient_extend (i : U ≤ V) (q : ℕ) :
    (enlargeH R (inclusion_sets i) q).app F ≫ (ambientFine R k V q).hom =
      (ambientFine R k U q).hom ≫ homologyMap (moduleMap R K i) q :=
  canonical_change (enlargeSupport R (inclusion_sets i)) (acyclic_on R k U) (acyclic_on R k V) q

theorem ambient_whole (q : ℕ) :
    (enlargeH R (toCompact W) q).app F ≫ (wholeFine R k q).hom =
      (ambientFine R k W q).hom ≫
        homologyMap (DerivedChange.cochain (enlargeSupport R (toCompact W)) K) q :=
  canonical_change (enlargeSupport R (toCompact W)) (acyclic_on R k W) _ q

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
