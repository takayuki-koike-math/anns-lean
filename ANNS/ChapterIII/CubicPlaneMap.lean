module

public import ANNS.ChapterIII.CubicAffine
public import ANNS.ChapterIII.PullbackChart
public import ANNS.ChapterIII.AtlasOpenMaps

/-! # ANNS III.2.47. The affine chart as an open immersion of locally ringed spaces -/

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

open ANNS.Projective Atlas ProjectiveAtlas
open scoped LinearAlgebra.Projectivization

namespace NodalCubic

theorem plane_regular : (plain 2).Regular (standard 2) plane :=
  fun z ↦ Atlas.inverse_regular (f := localMap zChart) (standard_chart 2) (Set.mem_univ z)

theorem plane_open : Topology.IsOpenEmbedding plane :=
  (localMap zChart).symm.isOpenEmbedding rfl

theorem reflects : (plain 2).Reflects (standard 2) plane := by
  intro z g hg
  apply (good_iff (standard_chart 2) (point_mem zChart z)).mpr
  change AnalyticAt ℂ (g ∘ plane) (ratios zChart (point zChart z))
  rw [ratios_point]
  exact hg

def chartMap : (plain 2).object ⟶ (standard 2).object := Atlas.morphism plane_regular

instance chartMap_open : LocallyRingedSpace.IsOpenImmersion chartMap.val :=
  Atlas.immersion plane_regular plane_open reflects

theorem preimage : plane ⁻¹' curve = affinePart := Set.ext plane_mem

end NodalCubic

end ANNS.ChapterIII.ComplexGeometry
