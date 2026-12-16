module

public import ANNS.ChapterII.OpenRegularFine

/-! # ANNS II.3.64–67. Smooth, continuous and locally constant scalars on an open manifold. -/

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
open scoped ContDiff Manifold
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H X]

theorem smooth_compatible :
    Compatible W (smoothFunctions I X) (smoothFunctions I (TopCat.of W)) :=
  fun _ _ ↦ contMDiffAt_subtype_iff

theorem continuous_compatible :
    Compatible W (continuousFunctions X) (continuousFunctions (TopCat.of W)) :=
  fun _ _ ↦ W.isOpenEmbedding'.continuousAt_iff

theorem locally_constant_compatible (S : Subring ℂ) :
    Compatible W (localValues X S) (localValues (TopCat.of W) S) := by
  intro f x
  apply and_congr_right
  intro _
  exact (Filter.eventually_map (m := (Subtype.val : W → X)) (f := nhds x)
    (P := fun y ↦ f y = f x.val)).symm.trans (by rw [W.isOpenEmbedding'.map_nhds_eq])

def smoothIso : onRing (smoothFunctions I X).sheaf W ≅ (smoothFunctions I (TopCat.of W)).sheaf :=
  iso _ _ _ (smooth_compatible W I)

def constantIso (S : Subring ℂ) :
    onRing (localValues X S).sheaf W ≅ (localValues (TopCat.of W) S).sheaf :=
  iso _ _ _ (locally_constant_compatible W S)

theorem smooth_square (S : Subring ℂ) :
    W.sheafRestrict.map (localToSmooth I X S) ≫ (smoothIso W I).hom =
      (constantIso W S).hom ≫ localToSmooth I (TopCat.of W) S := rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X]

omit [IsManifold I ∞ X] [T2Space X] in
include I in
theorem sigma_compact : SigmaCompactSpace W := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact H X
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace H W
  infer_instance

theorem smooth_fine (F : SheafOfModules.{u} (smoothFunctions I X).sheaf) :
    IsFine (X := TopCat.of W) (onRing (smoothFunctions I X).sheaf W)
      ((onOpen (smoothFunctions I X).sheaf W).obj F) := by
  have : SigmaCompactSpace W := sigma_compact W I
  exact on_open_fine W _ _ (smooth_compatible W I) (smooth_partitions I (TopCat.of W)) F

attribute [local instance] ANNS.ChapterII.sections_additive

theorem smooth_acyclic (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (F : SheafOfModules.{u} (smoothFunctions I X).sheaf)
    (α : R ⟶ (smoothFunctions I X).sheaf) :
    definition_3_48 (SheafOfModules.evaluation R (op W))
      ((SheafOfModules.restrictScalars α).obj F) := by
  have : SigmaCompactSpace W := sigma_compact W I
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace H W
  exact acyclic_of_fine W R _ (restrict_fine W _ R F α (smooth_fine W I F))

end ANNS.ChapterII.FunctionRegularity.OpenRestriction
