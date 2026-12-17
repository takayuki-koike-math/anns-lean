module

public import ANNS.ChapterIII.BundleCoordinateData

/-! # ANNS III.2.11. Promote linear coordinates on the prescribed family to actual trivializations -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]

namespace Coordinates

variable (c : Coordinates A V r)

@[instance_reducible] def fiberTopology : ∀ x, TopologicalSpace (V x) :=
  fun x ↦ TopologicalSpace.induced (c.pre (c.cover x).choose ∘
    @TotalSpace.mk X (H r) V x) inferInstance

def prebundle :
    letI := c.fiberTopology
    VectorPrebundle ℂ (H r) V :=
  letI := c.fiberTopology
  { pretrivializationAtlas := Set.range c.pre
    pretrivialization_linear' := by
      rintro _ ⟨i,rfl⟩
      exact ⟨fun x _ ↦ ⟨map_add (c.read i x),map_smul (c.read i x)⟩⟩
    pretrivializationAt := fun x ↦ c.pre (c.cover x).choose
    mem_base_pretrivializationAt := fun x ↦ (c.cover x).choose_spec
    pretrivialization_mem_atlas := fun x ↦ ⟨_,rfl⟩
    exists_coordChange := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      refine ⟨c.change i j,fun x hx ↦
        (c.change_good i j hx.1 hx.2).continuousAt.continuousWithinAt,?_⟩
      intro x hx v
      rw [c.pre_symm i hx.1]
      rfl
    totalSpaceMk_isInducing := fun _ ↦ ⟨rfl⟩ }

@[instance_reducible] def topology : TopologicalSpace (TotalSpace (H r) V) :=
  letI := c.fiberTopology
  c.prebundle.totalSpaceTopology

def triv (i : c.I) :
    letI := c.topology
    Trivialization (H r) (π (H r) V) :=
  letI := c.fiberTopology
  c.prebundle.trivializationOfMemPretrivializationAtlas (e := c.pre i) ⟨i,rfl⟩

theorem linear (i : c.I) :
    letI := c.topology
    (c.triv i).IsLinear ℂ := by
  let := c.topology
  exact ⟨fun x _ ↦ ⟨map_add (c.read i x),map_smul (c.read i x)⟩⟩

theorem hol :
    letI := c.topology
    BundleAtlas.Holomorphic A (plain r) c.triv := by
  let := c.topology
  intro i j z hz
  exact (action_iff.mpr (c.change_good i j (x := z.proj) hz.1 hz.2)) (c.read i z.proj z.snd)

end Coordinates

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
