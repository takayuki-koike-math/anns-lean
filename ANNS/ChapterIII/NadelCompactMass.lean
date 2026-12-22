module

public import ANNS.ChapterIII.NadelDiscrepancy

/-! # ANNS III.2.134. The positive continuous error denominator on a compactly supported right hand side -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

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


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

open scoped ENNReal
set_option maxHeartbeats 2100000

open LocalDolbeault WithLp DisplayProbe.ChernPart


omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem fieldMass_test_off (s : P.SingularMetric) (v : Tests P p q)
    (hv : Supported v.val K) {y : X} (hy : y ∉ K) :
    fieldMass g h s (testField g h v) y = 0 := by
  rw [fieldMass,testField,atFibre_norm_sq,point_off g h (.inl hv) hy,Complex.zero_re,mul_zero]

omit [T2Space X] in
theorem fieldMass_test_div {s : P.SingularMetric} {ε : X → ℝ}
    (hc : Continuous ε) (hp : ∀ x,0 < ε x) (v : Tests P p 1)
    (hi : Integrable (fieldMass g h s (testField g h v)) (dV g)) :
    Integrable (fun x ↦ fieldMass g h s (testField g h v) x / degreeFactor 1 ε x)
      (dV g) := by
  have hu : Continuous (fun x ↦ (ε x)⁻¹) := hc.inv₀ fun x ↦ (hp x).ne'
  obtain ⟨K,hK,hv⟩ := test_compact v
  obtain ⟨C,hC⟩ := (hK.image hu.norm).bddAbove
  simp only [degreeFactor,Nat.cast_one,one_mul,div_eq_mul_inv]
  apply (hi.norm.mul_const C).mono' (hi.aestronglyMeasurable.mul hu.aestronglyMeasurable)
  filter_upwards with y
  rw [Pi.mul_apply]
  by_cases hy : y ∈ K
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC (mem_image_of_mem _ hy)) (norm_nonneg _)
  simp only [fieldMass_test_off g h s v hv hy,norm_zero,zero_mul,le_refl]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry