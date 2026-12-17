module

public import ANNS.ChapterIII.IntegralPeriod
public import ANNS.ChapterIII.TangentTwist

/-! # ANNS III.2.25. The sign of the generator, with the holomorphic bundle identification -/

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

theorem generator_iff (z : H2) : z = integralC1 hyperplane ↔ period z = 1 :=
  ⟨fun h ↦ h.symm ▸ period_dual,fun h ↦ period_injective (h.trans period_dual.symm)⟩

theorem negative_iff (z : H2) : z = integralC1 taut ↔ period z = -1 :=
  ⟨fun h ↦ h.symm ▸ period_taut,fun h ↦ period_injective (h.trans period_taut.symm)⟩

/-- Remark III.2.25 with the integral degree and the analytic pairing. -/
theorem remark_2_25 :
    (∀ z : Ann, (tautCharts.map z : ℂ) = z.val⁻¹ ∧ (dualCharts.map z : ℂ) = z.val ∧
      (tangentCharts.map z : ℂ) = -z.val^2) ∧
    HolBundle.Isomorphic tangent (Tautological.twist (basis 1) 2) ∧
    period (integralC1 tangent) = 2 ∧ period (integralC1 hyperplane) = 1 ∧
    period (integralC1 taut) = -1 ∧
    (∀ x : H2, x = degree x • integralC1 hyperplane ∧ period x = (degree x : ℝ)) ∧
    integralC1 taut = -integralC1 hyperplane :=
  ⟨fun z ↦ ⟨taut_value z,dual_value z,tangent_value z⟩,tangent_twist,
    period_tangent,period_dual,period_taut,
    fun x ↦ ⟨positive_generator x,period_degree x⟩,inverse_classes⟩


end LineDegree

end ANNS.ChapterIII.ComplexGeometry
