module

public import ANNS.ChapterIII.BlowupClosed
public import ANNS.ChapterIII.BlowupManifold

/-! # ANNS III.2.15. Properness and the fiber over the center. -/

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

def exceptional (l : Direction n) : c.space := Points.above (p := p) l

theorem proj_exceptional (l : Direction n) : c.proj (c.exceptional l) = p := rfl

theorem exceptional_inner (l : Direction n) : c.exceptional l ∈ c.inner.source :=
  c.in_inner.mpr c.mem

theorem inner_exceptional (l : Direction n) :
    c.inner (c.exceptional l) = zeroSection (basis n) l := rfl

theorem hol_exceptional :
    (ProjectiveAtlas.standard n).Regular c.atlas c.exceptional := by
  intro l
  have ht : zeroSection (basis n) l ∈ c.inner.target := c.target
  exact ((c.inner_inv ht).comp (section_hol (basis n) l)).congr
    (Eventually.of_forall fun u ↦ c.ofLocal_zero u)

theorem over_center : c.proj ⁻¹' {p} = Set.range c.exceptional := by
  ext z
  exact ⟨fun h ↦ (fiber (n := n) z h).imp fun _ he ↦ he.symm,
    by rintro ⟨l,rfl⟩; exact rfl⟩

theorem compact (x : X) : IsCompact (c.proj ⁻¹' {x}) := by
  by_cases h : x = p
  · rw [h,c.over_center]
    exact isCompact_range c.hol_exceptional.continuous
  have he : c.proj ⁻¹' {x} = {c.outer.symm x} := by
    ext z
    change c.proj z = x ↔ z = c.outer.symm x
    refine ⟨fun he ↦ ?_,fun he ↦ he.symm ▸ c.proj_outer x⟩
    subst x
    exact (c.outer.left_inv (c.in_outer.mpr h)).symm
  rw [he]
  exact isCompact_singleton

theorem proper : IsProperMap c.proj :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨c.regular.continuous,c.closed,c.compact⟩

end Center

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
