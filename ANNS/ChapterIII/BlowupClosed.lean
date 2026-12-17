module

public import ANNS.ChapterIII.BlowupProjection

/-! # ANNS III.2.15. Images of closed sets, using properness of the tautological model. -/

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

open Atlas
open scoped LinearAlgebra.Projectivization

namespace PointBlowup

variable {A : Atlas X} {p : X}

namespace Center

variable (c : Center A p n)

open Tautological

variable [T1Space X]

theorem away_image {x : X} (h : x ≠ p) {S : Set c.space} :
    x ∈ c.proj '' S ↔ c.outer.symm x ∈ S := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    change c.outer.symm (c.outer z) ∈ S
    rwa [c.outer.left_inv (c.in_outer.mpr h)]
  exact fun hz ↦ ⟨_,hz,c.proj_outer x⟩

/-- Extend the part of a closed set in the inner chart by the whole complement
of that chart. This retains closedness and does not change any relevant fiber. -/
theorem local_image {x : X} (hx : x ∈ c.e.source) {S : Set c.space} :
    x ∈ c.proj '' S ↔ c.e x ∈ beta (basis n) ''
      (c.inner.target ∩ c.inner.symm ⁻¹' Sᶜ)ᶜ := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨c.inner z,?_,c.chart_proj z⟩
    rintro ⟨_,h⟩
    have hu := c.inner.left_inv (c.in_inner.mpr hx)
    exact h (hu.symm ▸ hz)
  · rintro ⟨w,hw,h⟩
    have ht : w ∈ c.inner.target := by
      change beta (basis n) w ∈ c.e.target
      rw [h]
      exact c.e.map_source hx
    refine ⟨c.inner.symm w,Classical.byContradiction fun hn ↦ hw ⟨ht,hn⟩,?_⟩
    rw [c.proj_chart,h,c.e.left_inv hx]

theorem closed : IsClosedMap c.proj := by
  intro S hS
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases h : x ∈ c.e.source
  · have hc := (Tautological.proper (basis n)).isClosedMap _
      (c.inner.symm.isOpen_inter_preimage hS.isOpen_compl).isClosed_compl
    have hm := (c.e.continuousAt h).preimage_mem_nhds
      (hc.isOpen_compl.mem_nhds (mt (c.local_image h).mpr hx))
    exact mem_of_superset (inter_mem (c.e.open_source.mem_nhds h) hm)
      fun y hy ↦ mt (c.local_image hy.1).mp hy.2
  · have hn : x ≠ p := by rintro rfl; exact h c.mem
    have hm := (c.lift_outside hn).1.preimage_mem_nhds
      (hS.isOpen_compl.mem_nhds (mt (c.away_image hn).mpr hx))
    exact mem_of_superset (inter_mem (c.outer.open_target.mem_nhds hn) hm)
      fun y hy ↦ mt (c.away_image hy.1).mp hy.2

end Center

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
