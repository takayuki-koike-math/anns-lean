module

public import ANNS.ChapterIII.TransportModeledAt

/-! # ANNS III.2.31(iii). Comparison over an open where two ambient ideals have the same stalks -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace LocalComparison

variable (J K : DefiningIdeal R) (U : Opens R.space)

abbrev source := J.object.restrict (J.pre U)
abbrev incl : source J U ⟶ J.object := LocRingSpC.inclusion _ _
abbrev ambient : source J U ⟶ R := incl J U ≫ J.inclusionMap

abbrev Agree := ∀ p ∈ U, J.atPoint p = K.atPoint p

theorem incl_mono : Mono (incl J U) :=
  let := OpenLift.incl_open J.object (J.pre U)
  OpenLift.mono (incl J U)

theorem ambient_mono : Mono (ambient J U) :=
  let := incl_mono J U
  inferInstanceAs (Mono (incl J U ≫ J.inclusionMap))

variable (h : Agree J K U)

include h in
theorem vanishes : K.Vanishes (ambient J U) := by
  have hj : J.Vanishes (ambient J U) :=
    (J.kills_iff _).mp (ClosedEmbedding.kills_comp _)
  rw [DefiningIdeal.vanishes_stalk] at hj ⊢
  intro p
  exact (h _ p.property).ge.trans (hj p)

def toOther : source J U ⟶ K.object := K.lift _ (vanishes J K U h)

theorem toOther_comp : toOther J K U h ≫ K.inclusionMap = ambient J U :=
  K.lift_comp _ _

theorem image : Set.range (toOther J K U h).val.base ⊆ Set.range (incl K U).val.base := by
  rw [OpenLift.incl_range]
  rintro _ ⟨p,rfl⟩
  change (toOther J K U h ≫ K.inclusionMap).val.base p ∈ U
  rw [toOther_comp]
  exact p.property

def arrow : source J U ⟶ source K U :=
  letI := OpenLift.incl_open K.object (K.pre U)
  OpenLift.factor (incl K U) _ (image J K U h)

theorem arrow_comp : arrow J K U h ≫ ambient K U = ambient J U := by
  let := OpenLift.incl_open K.object (K.pre U)
  have e : arrow J K U h ≫ incl K U = toOther J K U h :=
    OpenLift.factor_comp (incl K U) _ _
  rw [ambient,← Category.assoc,e,toOther_comp]

end LocalComparison

end ANNS.ChapterIII.ComplexGeometry
