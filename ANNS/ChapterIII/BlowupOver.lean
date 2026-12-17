module

public import ANNS.ChapterIII.BlowupChange

/-! # ANNS III.2.15. The isomorphism over X, also for locally ringed spaces over the complex numbers. -/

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

variable (d a : Center A p n)

def compare : c.atlas.Biholo d.atlas :=
  ⟨c.change d,c.transport_regular d,d.transport_regular c⟩

theorem compare_proj (z : c.space) : d.proj ((c.compare d).e z) = c.proj z :=
  c.transport_proj d z

theorem compare_comp (z : c.space) :
    (c.compare a).e z = (d.compare a).e ((c.compare d).e z) := c.transport_comp d a z

def morphism : c.atlas.object ⟶ A.object := Atlas.morphism c.regular

theorem over_ringed : (c.compare d).toIso.hom ≫ d.morphism = c.morphism :=
  Atlas.unique c.regular (fun z ↦ c.compare_proj d z)

theorem all_coordinates {m : ℕ} (b : Center A p m) :
    ∃ i : c.atlas.object ≅ b.atlas.object, i.hom ≫ b.morphism = c.morphism := by
  have he := Nat.succ.inj (b.dimension.symm.trans c.dimension)
  subst m
  exact ⟨(c.compare b).toIso,c.over_ringed b⟩

end Center

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
