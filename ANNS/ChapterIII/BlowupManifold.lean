module

public import ANNS.ChapterIII.BlowupProjection

/-! # ANNS III.2.15. The glued space is a complex manifold. -/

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

theorem countable [T1Space X] [SecondCountableTopology X] :
    SecondCountableTopology c.space := by
  apply c.cover.countable
  intro i
  cases i
  · exact inferInstanceAs (SecondCountableTopology X)
  · let := ProjectiveAtlas.countable (E := H (n+1))
    exact (incidenceHomeo (basis n)).secondCountableTopology

theorem separated [T2Space X] : T2Space c.space := by
  apply c.cover.separated c.regular.continuous
  intro z w he
  by_cases h : c.proj z = p
  · refine ⟨true,(incidenceHomeo (basis n)).symm.t2Space,c.in_inner.mpr ?_,c.in_inner.mpr ?_⟩
    · rw [h]; exact c.mem
    · rw [← he,h]
      exact c.mem
  exact ⟨false,inferInstanceAs (T2Space X),c.in_outer.mpr h,c.in_outer.mpr (he ▸ h)⟩

theorem manifold [T2Space X] [SecondCountableTopology X] :
    IsComplexManifold c.atlas.object := by
  let := c.countable
  let := c.separated
  exact c.atlas.manifold

end Center

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
