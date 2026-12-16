module

public import ANNS.ChapterII.SupportChangeFine
public import ANNS.ChapterII.LocalDRClass

/-! # ANNS II.3.68–73. Underlying additive cohomology on actual representatives. -/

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
variable {A : Type u} [Ring A] (K : CochainComplex (ModuleCat.{u} A) ℕ)
open HomologicalComplex
namespace RelativeClass

attribute [local instance] MayerVietoris.identityForget MayerVietoris.identityAdditive
  MayerVietoris.identityHomology

abbrev U (A : Type u) [Ring A] := forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}
abbrev underlying := ((U A).mapHomologicalComplex _).obj K

def cycles (q : ℕ) : (U A).obj (K.cycles q) ⟶ (underlying K).cycles q :=
  ((K.sc q).mapCyclesIso (U A)).inv

theorem cycles_val (q : ℕ) :
    cycles K q ≫ (underlying K).iCycles q = (U A).map (K.iCycles q) :=
  (Iso.inv_comp_eq _).mpr ((K.sc q).mapCyclesIso_hom_iCycles (U A)).symm

theorem map_π (q : ℕ) :
    (U A).map (K.homologyπ q) ≫ ((K.sc q).mapHomologyIso (U A)).inv =
      cycles K q ≫ (underlying K).homologyπ q :=
  LocalDeRham.Diagram.map_π _ _

theorem cocycleClass (q : ℕ) (z : K.cycles q) (x : (underlying K).X q)
    (hx : (underlying K).d q (q+1) x = 0) (he : K.iCycles q z = x) :
    ((K.sc q).mapHomologyIso (U A)).inv (K.homologyπ q z) =
      MayerVietoris.cocycleClass (underlying K) q x hx := by
  refine (ConcreteCategory.congr_hom (map_π K q) z).trans ?_
  apply congrArg ((underlying K).homologyπ q)
  apply (AddCommGrpCat.mono_iff_injective ((underlying K).iCycles q)).mp inferInstance
  exact (ConcreteCategory.congr_hom (cycles_val K q) z).trans
    (he.trans ((underlying K).i_cyclesMk _ _ _ _).symm)

end RelativeClass

end ANNS.ChapterII.SheafModules
