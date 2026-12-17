module

public import ANNS.ChapterIII.BlowupProper

/-! # ANNS III.2.15. The exceptional hypersurface and its holomorphic projective coordinates. -/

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

abbrev divisor := c.proj ⁻¹' ({p} : Set X)

theorem inner_at (z : c.divisor) : z.val ∈ c.inner.source :=
  c.in_inner.mpr ((show c.proj z.val = p from z.property).symm ▸ c.mem)

theorem divisor_chart {z : c.space} (hz : z ∈ c.inner.source) :
    z ∈ c.divisor ↔ c.inner z ∈ centerFiber (basis n) := by
  change c.proj z = p ↔ beta (basis n) (c.inner z) = 0
  rw [c.chart_proj,c.eq_iff (c.in_inner.mp hz)]

def adapted (z : c.divisor) : Slice.Frame c.atlas z n 1 :=
  let a := centered (basis n) ⟨c.inner z.val,(c.divisor_chart (c.inner_at z)).mp z.property⟩
  { e := c.inner.trans a.e
    admitted := pull_chart c.inner (fun _ ↦ c.inner_hol) (fun _ ↦ c.inner_inv) a.admitted
    mem := ⟨c.inner_at z,a.mem⟩
    zero := a.zero
    locus := fun y hy ↦ (c.divisor_chart hy.1).trans (a.locus (c.inner y) hy.2) }

theorem hypersurface : IsSubmanifold c.atlas c.divisor where
  closed := isClosed_singleton.preimage c.regular.continuous
  local_model z := ⟨n,1,⟨c.adapted z⟩⟩

theorem dimensions (z : c.divisor) :
    c.hypersurface.atlas.dim z = n ∧ c.hypersurface.codim z = 1 ∧
      c.atlas.dim z.val = n+1 :=
  ⟨(c.hypersurface.dimension_eq (c.adapted z) (c.adapted z).here).1,
    (c.hypersurface.dimension_eq (c.adapted z) (c.adapted z).here).2,(c.adapted z).dimension⟩

def exceptionalIso : (ProjectiveAtlas.standard n).Biholo c.hypersurface.atlas where
  e := {
    toFun l := ⟨c.exceptional l,rfl⟩
    invFun z := line (basis n) (c.inner z.val)
    left_inv _ := rfl
    right_inv := by
      rintro ⟨z,hz⟩
      obtain ⟨l,rfl⟩ := show z ∈ Set.range c.exceptional by rw [← c.over_center]; exact hz
      rfl }
  hol := (c.hypersurface.regular_iff _).mpr c.hol_exceptional
  inv z := (projection (basis n) _).comp
    ((c.inner_hol (c.inner_at z)).comp (c.hypersurface.inclusion z))

end Center

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
