module

public import ANNS.ChapterII.OpenRegularBackward

/-! # ANNS II.3.64–67. Fineness and acyclicity on open subspaces by partitions there. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Filter Topology

namespace ANNS.ChapterII.FunctionRegularity.OpenRestriction

universe u
open SheafModules
open SheafModules.CompactMV.Intrinsic (ambient onRing onOpen inc)

variable {X : TopCat.{u}} (W : Opens X) (P : FunctionRegularity X)
    (Q : FunctionRegularity (TopCat.of W))
open SheafModules.OpenDerived (modules)
attribute [local instance] ANNS.ChapterII.sections_additive

theorem on_open_fine (h : Compatible W P Q) (hp : Q.Partitions)
    (F : SheafOfModules.{u} P.sheaf) :
    IsFine (X := TopCat.of W) (onRing P.sheaf W) ((onOpen P.sheaf W).obj F) := by
  let M := (onOpen P.sheaf W).obj F
  let N := (SheafOfModules.restrictScalars (fromLocal W P Q h)).obj M
  exact fine_restrict (X := TopCat.of W) _ (toLocal W P Q h) N (Q.fine_of_partitions hp N)

variable (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

theorem restrict_fine (F : SheafOfModules.{u} P.sheaf) (α : R ⟶ P.sheaf)
    (hf : IsFine (X := TopCat.of W) (onRing P.sheaf W) ((onOpen P.sheaf W).obj F)) :
    IsFine (X := TopCat.of W) (onRing R W)
      ((onOpen R W).obj ((SheafOfModules.restrictScalars α).obj F)) := by
  exact fine_restrict (X := TopCat.of W) _ (W.sheafRestrict.map α)
    ((onOpen P.sheaf W).obj F) hf

theorem acyclic_iff (F : SheafOfModules.{u} R) :
    definition_3_48 (SheafOfModules.evaluation R (op W)) F ↔
      definition_3_48 (SheafModules.OpenDerived.localEval R W) ((onOpen R W).obj F) := by
  let S := SheafModules.OpenDerived.scalars R W
  constructor
  · intro h q hq
    have he : IsZero (S.obj ((SheafModules.OpenDerived.localEval R W).rightDerived q |>.obj
        ((onOpen R W).obj F))) := (h q hq).of_iso ((modules R W q).app F).symm
    apply (IsZero.iff_id_eq_zero _).mpr
    apply S.map_injective
    exact he.eq_of_src _ _
  · intro h q hq
    exact (S.map_isZero (h q hq)).of_iso ((modules R W q).app F)

theorem acyclic_of_fine [T2Space W] [ParacompactSpace W] (F : SheafOfModules.{u} R)
    (h : IsFine (X := TopCat.of W) (onRing R W) ((onOpen R W).obj F)) :
    definition_3_48 (SheafOfModules.evaluation R (op W)) F :=
  (acyclic_iff W R F).mpr (proposition_3_63_iii (X := TopCat.of W) _ _ h).2

end ANNS.ChapterII.FunctionRegularity.OpenRestriction
