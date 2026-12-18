module

public import ANNS.ChapterIII.InverseImageCriterion
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! # ANNS III.2.28. Direct image along an inducing map is fully faithful for ring sheaves -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII.Ringed

namespace Embedding

variable {X Y : TopCat.{0}} (i : X ⟶ Y) (hi : Topology.IsInducing i)

abbrev direct := TopCat.Sheaf.pushforward CommRingCat.{0} i
abbrev adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{0} i

include hi in
theorem counit_iso (F : X.Sheaf CommRingCat.{0}) : IsIso ((adj i).counit.app F) := by
  let f : definition_3_89 X F ⟶ definition_3_89 Y ((direct i).obj F) :=
    definition_3_92 i (𝟙 _)
  have h : IsIso (adjointSharp f) :=
    inverse_image_of_inducing f hi (show IsIso (𝟙 ((direct i).obj F).obj) by infer_instance)
  rw [← (adj i).homEquiv_symm_id]
  exact h

def fullyFaithful (hi : Topology.IsInducing i) : (direct i).FullyFaithful :=
  letI : ∀ F, IsIso ((adj i).counit.app F) := counit_iso i hi
  letI : IsIso (adj i).counit := NatIso.isIso_of_isIso_app _
  (adj i).fullyFaithfulROfIsIsoCounit

end Embedding

end ANNS.ChapterIII.ComplexGeometry
