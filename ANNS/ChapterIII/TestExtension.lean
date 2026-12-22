module

public import ANNS.ChapterIII.DolbeaultHilbert

/-! # ANNS III.2.107. Bounded linear maps on smooth compact tests extend to the actual completion -/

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
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


open UniformSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem extends_tests (T : Tests P p q →ₗ[ℂ] F)
    (hT : ∃ C, ∀ v, ‖T v‖ ≤ C * ‖embed g h p q v‖) :
    ∃ L : L2Forms g h p q →L[ℂ] F, ∀ v, L (embed g h p q v) = T v := by
  let e := (Completion.toComplₗᵢ : TestMetric g h p q →ₗᵢ[ℂ] L2Forms g h p q)
  let U := T.comp (toMetric g h p q).symm.toLinearMap
  obtain ⟨C,hc⟩ := hT
  have hn (v) : ‖U v‖ ≤ C * ‖v‖ := by
    obtain ⟨a,rfl⟩ := (toMetric g h p q).surjective v
    change ‖T ((toMetric g h p q).symm (toMetric g h p q a))‖ ≤ _
    rw [LinearEquiv.symm_apply_apply,← e.norm_map]
    exact hc a
  let L := U.mkContinuous C hn
  refine ⟨L.extend e.toContinuousLinearMap,fun v ↦ ?_⟩
  have he := L.extend_eq (e := e.toContinuousLinearMap) (Completion.denseRange_coe)
    (Completion.isUniformInducing_coe _) (toMetric g h p q v)
  refine he.trans ?_
  exact congrArg T ((toMetric g h p q).symm_apply_apply v)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
