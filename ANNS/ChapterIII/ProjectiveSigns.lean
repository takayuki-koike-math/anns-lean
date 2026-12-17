module

public import ANNS.ChapterIII.ProjectiveTransitions
public import ANNS.ChapterIII.ProjectiveMass

/-! # ANNS III.2.25. Signs and generators of integral second cohomology with the complex orientation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace LineDegree

open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ContinuousAtlas ExponentialSequence
attribute [local instance] OrderedCech.has_ext

variable {ι κ τ : Type}

open ProjectiveMetric ProjectiveMetric.Annuli AnnularExponential ANNS.LineClass

open ProjectiveAtlas HolBundle
open scoped LinearAlgebra.Projectivization
set_option maxRecDepth 4096

theorem dual_map : dualCharts.map = coordinateUnit := by
  apply ContinuousMap.ext
  intro z
  exact Units.ext (dual_value z)

theorem taut_map : tautCharts.map = coordinateUnit⁻¹ := by
  apply ContinuousMap.ext
  intro z
  exact Units.ext (taut_value z)

theorem tangent_map : tangentCharts.map =
    ContinuousMap.const Ann (-1:ℂˣ) * (coordinateUnit * coordinateUnit) := by
  apply ContinuousMap.ext
  intro z
  apply Units.ext
  rw [tangent_value,ContinuousMap.mul_apply,ContinuousMap.mul_apply,ContinuousMap.const_apply,
    Units.val_mul,Units.val_mul,Units.val_neg,Units.val_one]
  change -z.val^2 = -1 * (z.val*z.val)
  ring

theorem wind_const (u : ℂˣ) : wind (ContinuousMap.const Ann u) = 0 := by
  obtain ⟨a,ha⟩ := exp_surjective u
  exact wind_exp _ (ContinuousMap.const _ a) (fun _ ↦ ha)

theorem degree_dual : degree (integralC1 hyperplane) = 1 := by
  rw [dualCharts.degree_c1,dual_map,wind_coordinate]

theorem degree_taut : degree (integralC1 taut) = -1 := by
  rw [tautCharts.degree_c1,taut_map]
  have h := wind_mul coordinateUnit coordinateUnit⁻¹
  rw [mul_inv_cancel,wind_coordinate] at h
  have e : wind 1 = 0 := wind_const 1
  omega

theorem degree_tangent : degree (integralC1 tangent) = 2 := by
  rw [tangentCharts.degree_c1,tangent_map,wind_mul,wind_const,wind_mul,wind_coordinate]
  norm_num

theorem integral_degree : integral ProjectiveMetric.chern = (degree (integralC1 tangent) : ℝ) := by
  rw [integral_chern,degree_tangent,Int.cast_ofNat]

theorem tangent_twice : integralC1 tangent = integralC1 hyperplane + integralC1 hyperplane := by
  apply degree.injective
  rw [map_add,degree_tangent,degree_dual]
  norm_num

theorem inverse_classes : integralC1 taut = -integralC1 hyperplane := by
  apply degree.injective
  rw [map_neg,degree_taut,degree_dual]

theorem positive_generator (z : H2) : z = degree z • integralC1 hyperplane := by
  apply degree.injective
  rw [map_zsmul,degree_dual,zsmul_eq_mul,Int.cast_id,mul_one]


end LineDegree

end ANNS.ChapterIII.ComplexGeometry
