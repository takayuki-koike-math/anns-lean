module

public import ANNS.ChapterIII.ProjectiveInfinity
public import ANNS.ChapterII.AnnulusBoundaryLift

/-! # ANNS III.2.25. Coordinates of the affine chart and continuity in both directions -/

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

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveMetric

open ProjectiveAtlas FubiniStudy HolBundle
open scoped ComplexConjugate ComplexOrder Matrix

namespace Annuli

open AnnularExponential

abbrev coord (i : Fin 2) (x : Space 1) := patch i x 0

theorem coord_affine (i : Fin 2) (z : ℂ) : coord i (affinePoint i z) = z :=
  congrFun (affine_chart _ _) 0

theorem affine_mem (i : Fin 2) (z : ℂ) : affinePoint i z ∈ (patch i).source :=
  (patch i).map_target (mem_univ _)

theorem affine_coord {i : Fin 2} {x : Space 1} (hi : x ∈ (patch i).source) :
    affinePoint i (coord i x) = x :=
  (congrArg (patch i).symm (lineHomeo.apply_symm_apply (patch i x))).trans
    ((patch i).left_inv hi)

theorem affine_cont (i : Fin 2) : Continuous (affinePoint i) :=
  (continuous_point (pivot (n := 1) i)).comp lineHomeo.continuous

theorem coord_cont (i : Fin 2) : ContinuousOn (coord i) (patch i).source :=
  (continuous_apply (0 : Fin 1)).comp_continuousOn (patch i).continuousOn

def annulusMap (z : AnnularExponential.domain) : Space 1 := affinePoint 1 z.val

theorem annulusMap_cont : Continuous annulusMap := (affine_cont 1).comp continuous_subtypeVal

theorem annulusMap_z (z : AnnularExponential.domain) : coord 1 (annulusMap z) = z.val :=
  coord_affine _ _

theorem annulusMap_w (z : AnnularExponential.domain) : coord 0 (annulusMap z) = z.val⁻¹ :=
  (overlap_coord (show (1:Fin 2) ≠ 0 by decide) (affine_mem 1 _)).trans
    (congrArg Inv.inv (annulusMap_z _))

theorem annulusMap_mem (i : Fin 2) (z : AnnularExponential.domain) :
    annulusMap z ∈ (patch i).source := by
  fin_cases i
  · exact (other_source 1 0 (by decide) _).mpr (nonzero z)
  · exact affine_mem _ _

end Annuli

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
