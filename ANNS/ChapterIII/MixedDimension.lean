module

public import ANNS.ChapterIII.MixedConnected
public import ANNS.ChapterIII.DimensionOfUnion

/-! # ANNS III.2.41. A connected reduced space whose local dimension jumps from one to two -/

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

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Dimension

open Branches
open scoped ENat

namespace Mixed

open Atlas

theorem ambient_dim (S : Set (H 3)) (p : (ambient.vanishing S).base) :
    localDim (ambient.vanishing S).object p =
      ofGerm ambient.object p.val (setGerm ambient.object p.val S) := by
  rw [ofGerm,germIdeal_eq,atlas_vanishing]
  exact (ringKrullDim_eq_of_ringEquiv ((ambient.vanishing S).stalkQuotient p)).symm

theorem plane_dim (p : M.base) (hp : p.val ∈ plane) : localDim M.object p = 2 := by
  by_cases ha : p.val ∈ axis
  · let u : (ambient.vanishing plane).base :=
      ⟨p.val,(vanishing_support plane_smooth.analytic).ge hp⟩
    let v : (ambient.vanishing axis).base :=
      ⟨p.val,(vanishing_support axis_smooth.analytic).ge ha⟩
    have he : localDim M.object p =
        max (localDim (ambient.vanishing plane).object u)
          (localDim (ambient.vanishing axis).object v) := by
      refine (ambient_dim (plane ∪ axis) p).trans ?_
      rw [ambient_dim plane u,ambient_dim axis v]
      exact Dimension.union (example_2_31_i ambient.manifold) p.val plane axis
    rw [he,smooth (pure_closed plane_smooth planeFrame u),
      smooth (pure_closed axis_smooth axisFrame v)]
    norm_num
  simpa using Dimension.smooth (at_plane p ha)

theorem axis_dim (p : M.base) (hp : p.val ∉ plane) : localDim M.object p = 1 := by
  simpa using Dimension.smooth (at_axis p hp)

def vertex : M.base := ⟨(0 : H 3),support.ge (Or.inl rfl)⟩

def onLine (z : ℂ) : M.base :=
  ⟨(fun i : Fin 3 ↦ if i = 2 then z else 0),support.ge (Or.inr
    ⟨ite_eq_right (by decide),ite_eq_right (by decide)⟩)⟩

theorem line_dim {z : ℂ} (hz : z ≠ 0) : localDim M.object (onLine z) = 1 := by
  refine axis_dim _ ?_
  intro h
  change (if (2 : Fin 3) = 2 then z else (0:ℂ)) = 0 at h
  rw [ite_eq_left rfl] at h
  exact hz h

theorem vertex_dim : localDim M.object vertex = 2 := plane_dim _ rfl

theorem global_dim : dim M.object = 2 := by
  refine le_antisymm (iSup_le fun p ↦ ?_) (vertex_dim.ge.trans (local_le _ _))
  by_cases h : p.val ∈ plane
  · exact (plane_dim p h).le
  rw [axis_dim p h]
  norm_num

theorem not_pure (n : ℕ) : ¬ Pure M.object n := by
  intro h
  have e := (line_dim one_ne_zero).symm.trans
    ((h.2 _).trans (h.dim_eq.symm.trans global_dim))
  norm_num at e

theorem connected_example :
    IsComplexSpace M.object ∧ Reduced M.object ∧ ConnectedSpace M.object.space ∧
      dim M.object = 2 ∧ localDim M.object vertex = 2 ∧
      localDim M.object (onLine 1) = 1 ∧ ∀ n, ¬ Pure M.object n :=
  ⟨modelSpace.1,modelSpace.2,connected,global_dim,vertex_dim,line_dim one_ne_zero,not_pure⟩

end Mixed

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
