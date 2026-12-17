module

public import ANNS.ChapterIII.BlowdownChart
public import ANNS.ChapterIII.SubmanifoldMaps

/-! # ANNS III.2.15. The origin fiber is a smooth hypersurface with the projective atlas. -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open ANNS.Projective Atlas ProjectiveAtlas HolBundle Bundle
open scoped LinearAlgebra.Projectivization Bundle

namespace Tautological

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {p : ℙ ℂ E}

variable (b : E ≃L[ℂ] H (n+1))

abbrev centerFiber := beta b ⁻¹' ({0} : Set E)

theorem normal_coordinate (e : Frame E n) (z : Total b) :
    Slice.last n 1 (coord b e z) = fun _ ↦ lead e (beta b z) :=
  congrArg Prod.snd (blocks_read b e z)

theorem normal_zero {e : Frame E n} {z : Total b} (hz : line b z ∈ window e) :
    z ∈ centerFiber b ↔ Slice.last n 1 (coord b e z) = 0 := by
  rw [normal_coordinate]
  change beta b z = 0 ↔ _
  constructor
  · intro he
    rw [he,map_zero]
    rfl
  · intro he
    have h : lead e (beta b z) = 0 := congrFun he 0
    exact (factor b (e := e) hz).trans (by rw [h,zero_smul])

def slice (z : centerFiber b) (e : Frame E n) (hz : line b z.val ∈ window e) :
    Slice.Frame (structureAtlas b) z n 1 where
  e := (coord b e).trans (translate (coord b e z.val))
  admitted := admits_shift (admitted b e) _
  mem := ⟨hz,mem_univ _⟩
  zero := sub_self _
  locus y hy := by
    change y ∈ centerFiber b ↔ Slice.last n 1 (coord b e y - coord b e z.val) = 0
    rw [map_sub,(normal_zero b hz).mp z.property,sub_zero]
    exact normal_zero b (e := e) hy.1

def centered (z : centerFiber b) : Slice.Frame (structureAtlas b) z n 1 :=
  slice b z _ ((coordinates b).cover z.val.proj).choose_spec

theorem hypersurface : IsSubmanifold (structureAtlas b) (centerFiber b) where
  closed := isClosed_singleton.preimage (continuous_beta b)
  local_model z := ⟨n,1,⟨centered b z⟩⟩

theorem dimension (z : centerFiber b) :
    (hypersurface b).atlas.dim z = n ∧ (hypersurface b).codim z = 1 :=
  (hypersurface b).dimension_eq (centered b z) (centered b z).here

def exceptionalIso : (atlas b).Biholo (hypersurface b).atlas where
  e := (exceptional b).toEquiv
  hol := ((hypersurface b).regular_iff _).mpr (section_hol b)
  inv := (projection b).comp (hypersurface b).inclusion

end Tautological

end ANNS.ChapterIII.ComplexGeometry
