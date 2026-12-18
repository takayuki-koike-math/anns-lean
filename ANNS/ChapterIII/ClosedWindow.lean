module

public import ANNS.ChapterIII.LocalComparison
public import ANNS.ChapterIII.ModelStalk

/-! # ANNS III.2.34. The inclusion of the quotient on an open window and its stalk kernel -/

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

namespace LocalCoordinates

open Atlas

variable {Ω : Opens (H n)} {Δ : Opens (H m)}

open LocalComparison

variable (J : DefiningIdeal R) (U : Opens R.space)

theorem range_ambient :
    Set.range (ambient J U).val.base ⊆ Set.range (LocRingSpC.inclusion R U).val.base := by
  rw [OpenLift.incl_range]
  rintro _ ⟨p,rfl⟩
  exact p.property

def inside : source J U ⟶ R.restrict U :=
  letI := OpenLift.incl_open R U
  OpenLift.factor _ (ambient J U) (range_ambient J U)

theorem inside_comp : inside J U ≫ LocRingSpC.inclusion R U = ambient J U :=
  letI := OpenLift.incl_open R U
  OpenLift.factor_comp _ (ambient J U) (range_ambient J U)

theorem inside_base (p : J.pre U) :
    (inside J U).val.base p = (⟨p.val.val,p.property⟩ : U) :=
  Subtype.ext (congrArg (fun f : source J U ⟶ R ↦ f.val.base p) (inside_comp J U))

def down (p : U) : LocalRing (R.restrict U) p ≃+* LocalRing R p.val :=
  letI := OpenLift.incl_open R U
  (openStalk (LocRingSpC.inclusion R U) p).symm

theorem ambient_kernel (p : J.pre U) (z : LocalRing R p.val.val) :
    (ambient J U).val.stalkMap p z = 0 ↔ z ∈ J.atPoint p.val.val := by
  let := OpenLift.incl_open J.object (J.pre U)
  unfold LocalComparison.ambient
  rw [LocRingSpC.comp_stalk]
  change openStalk (incl J U) p (J.germRestrict p.val z) = 0 ↔ _
  rw [map_eq_zero_iff _ (openStalk (incl J U) p).injective,← J.germRestrict_ker p.val]
  rfl

end LocalCoordinates

end ANNS.ChapterIII.ComplexGeometry
