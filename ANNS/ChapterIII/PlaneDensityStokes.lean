module

public import ANNS.ChapterIII.PlaneDerivatives

/-! # ANNS III.2.25. Compactly supported Stokes in the complex orientation dx ∧ dy -/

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

open MeasureTheory

open Bidegree Bidegree.WithFrame Presentation
set_option maxRecDepth 4096

theorem plane_stokes {U : Opens (H 1)} (hu : ∀ x, x ∈ U) (u : Local U)
    (hc : HasCompactSupport (fun z : ℂ ↦ evaluate U (lineHomeo z) u)) :
    (∫ z, area (evaluate U (lineHomeo z) (d (direction U) u))) = 0 := by
  obtain ⟨hi,hi'⟩ := dolbeault_integral hu u hc .hol
  obtain ⟨hj,hj'⟩ := dolbeault_integral hu u hc .anti
  have he : (∫ z, Bidegree.density 1 (evaluate U (lineHomeo z) (d (direction U) u))) = 0 := by
    change (∫ z, Bidegree.density 1
      (evaluate U (lineHomeo z) (onForms U .hol u + onForms U .anti u))) = 0
    simp_rw [map_add]
    rw [integral_add hi hj,hi',hj',add_zero]
  have ht : Integrable (fun z ↦ Bidegree.density 1
      (evaluate U (lineHomeo z) (d (direction U) u))) := by
    simp only [d,LinearMap.add_apply,map_add]
    exact hi.add hj
  simp_rw [area_eq]
  rw [integral_const_mul,show (∫ z, (Bidegree.density 1
    (evaluate U (lineHomeo z) (d (direction U) u))).re) = _ from integral_re ht,he]
  simp

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
