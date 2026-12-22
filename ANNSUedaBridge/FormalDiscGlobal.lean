module

public import ANNSUedaBridge.FormalDiscChart
public import ANNS.ChapterII.RingedInverseImage
public import ANNS.ChapterIII.ScalarGerm

/-! # ANNS IV.2.10. Global sections and the unique stalk -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalDisc

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

namespace Point
variable (r : ℕ)

theorem singleton : Subsingleton (space r).space :=
  ⟨fun a b => (equal_center r a).trans (equal_center r b).symm⟩

def globalGerm : Ringed.Sections (space r).space ⊤ ≃+* LocalRing (space r) (center r) :=
  let := singleton r
  RingEquiv.ofBijective (LocalCoordinates.globalGerm (space r) (center r))
    (germ_point_bijective (X:=(space r).space.toTopCat) (center r) (space r).space.presheaf)

def global : Ringed.Sections (space r).space ⊤ ≃+* formalRing r :=
  (globalGerm r).trans (stalk r)

theorem vanishes (a : LocalRing (space r) (center r)) :
    (space r).germValue (center r) a = 0 ↔ MvPowerSeries.constantCoeff (stalk r a) = 0 := by
  rw [LocRingSpC.germValue_eq_zero]
  change ¬ IsUnit a ↔ _
  rw [← isUnit_map_iff (stalk r) a,ANNS.ChapterI.example_5_18_units r,ne_eq,not_not]

theorem all_values_zero (s : Ringed.Sections (space r).space ⊤) :
    s ∈ (Intrinsic.ideal (space r)).onOpen ⊤ ↔ global r s ∈ axes r := by
  rw [Intrinsic.sections,zero_variables,RingHom.mem_ker]
  refine ⟨fun g => (vanishes r (globalGerm r s)).mp (g ⟨center r,trivial⟩),?_⟩
  intro hs y
  rw [show y = (⟨center r,trivial⟩ : (⊤ : Opens (space r).space)) from
    Subtype.ext (equal_center r y.val)]
  exact (vanishes r (globalGerm r s)).mpr hs

theorem map_variables :
    ((Intrinsic.ideal (space r)).onOpen ⊤).map (global r).toRingHom = axes r := by
  ext z
  obtain ⟨s,rfl⟩ := (global r).surjective z
  rw [Ideal.mem_map_iff_of_surjective (global r).toRingHom (global r).surjective]
  exact ⟨fun ⟨u,hu,e⟩ => (all_values_zero r s).mp ((global r).injective e ▸ hu),
    fun h => ⟨s,(all_values_zero r s).mpr h,rfl⟩⟩

end Point

end FormalDisc
end
end ANNS.ChapterIV.JetTopology
