module

public import ANNS.ChapterIII.OpenFactorization
public import ANNS.ChapterIII.PulledEquations

/-! # ANNS III.2.31. Maps between a model of the pulled equations and the open part of the closed subspace -/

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

namespace ClosedChart

variable {S L : LocRingSpC} (J : DefiningIdeal R) (K : DefiningIdeal S) (i : S ⟶ R)

variable [LocallyRingedSpace.IsOpenImmersion i.val] (h : Matches J K i)

abbrev window : Opens J.object.space := J.pre (OpenLift.image i)

abbrev subset := J.object.restrict (window J i)

abbrev incl : subset J i ⟶ J.object := LocRingSpC.inclusion _ _

theorem incl_mono : Mono (incl J i) :=
  let := OpenLift.incl_open J.object (window J i)
  OpenLift.mono (LocRingSpC.inclusion J.object (window J i))

theorem comp_range : Set.range (incl J i ≫ J.inclusionMap).val.base ⊆ Set.range i.val.base :=
  by rintro _ ⟨p,rfl⟩; exact p.property

def ambient : subset J i ⟶ S :=
  OpenLift.factor i (incl J i ≫ J.inclusionMap) (comp_range J i)

theorem ambient_comp : ambient J i ≫ i = incl J i ≫ J.inclusionMap :=
  OpenLift.factor_comp _ _ _

include h in
theorem kills_ambient : K.Vanishes (ambient J i) := by
  rw [h (ambient J i),ambient_comp]
  exact (J.kills_iff _).mp (ClosedEmbedding.kills_comp _)

def forward : subset J i ⟶ K.object :=
  K.lift (ambient J i) (kills_ambient J K i h)

theorem forward_comp : forward J K i h ≫ K.inclusionMap = ambient J i :=
  K.lift_comp _ _

omit [LocallyRingedSpace.IsOpenImmersion i.val] in
include h in
theorem kills_inclusion : J.Vanishes (K.inclusionMap ≫ i) := by
  refine (h K.inclusionMap).mp ?_
  exact fun _ s ↦ (K.kernel_iff s).mpr

def fromModel : K.object ⟶ J.object :=
  J.lift (K.inclusionMap ≫ i) (kills_inclusion J K i h)

omit [LocallyRingedSpace.IsOpenImmersion i.val] in
theorem fromModel_comp : fromModel J K i h ≫ J.inclusionMap = K.inclusionMap ≫ i :=
  J.lift_comp _ _

theorem model_range :
    Set.range (fromModel J K i h).val.base ⊆ Set.range (incl J i).val.base := by
  rw [OpenLift.incl_range]
  rintro _ ⟨p,rfl⟩
  exact ⟨K.j p,(congrArg (fun u : K.object ⟶ R ↦ u.val.base p) (fromModel_comp J K i h)).symm⟩

end ClosedChart

end ANNS.ChapterIII.ComplexGeometry
