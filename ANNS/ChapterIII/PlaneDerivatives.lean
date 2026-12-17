module

public import ANNS.ChapterIII.PlaneParts
public import ANNS.ChapterIII.BoundaryCoefficient

/-! # ANNS III.2.25. The integral of each compactly supported Dolbeault derivative vanishes -/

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

variable {U : Opens (H 1)}

theorem wirtinger_integral (hu : ∀ x, x ∈ U) (a : Scalar U)
    (hc : HasCompactSupport (a.val ∘ lineHomeo)) (s : Side) :
    Integrable (fun z ↦ (partialOp (direction U) s 0 a).val (lineHomeo z)) ∧
      (∫ z, (partialOp (direction U) s 0 a).val (lineHomeo z)) = 0 := by
  obtain ⟨hi,hi'⟩ := directional_integral hu a hc 1
  obtain ⟨hj,hj'⟩ := directional_integral hu a hc Complex.I
  have h : lineMap 1 = OneOne.e 0 := by
    ext i
    rw [Subsingleton.elim i 0]; simp [lineMap,OneOne.e]
  have h' : lineMap Complex.I = Complex.I • OneOne.e 0 := by
    rw [← h]
    ext i
    simp [lineMap]
  rw [h] at hi hi'
  rw [h'] at hj hj'
  have e : (fun z ↦ (partialOp (direction U) s 0 a).val (lineHomeo z)) =
      fun z ↦ (1/2:ℂ) * ((direction U (OneOne.e 0) a).val (lineHomeo z) +
        phaseD s * (direction U (Complex.I • OneOne.e 0) a).val (lineHomeo z)) := rfl
  rw [e]
  exact ⟨(hi.add (hj.const_mul _)).const_mul _,by
    rw [integral_const_mul,integral_add hi (hj.const_mul _),integral_const_mul,hi',hj']
    ring⟩

theorem dolbeault_integral (hu : ∀ x, x ∈ U) (u : Local U)
    (hc : HasCompactSupport (fun z : ℂ ↦ evaluate U (lineHomeo z) u)) (s : Side) :
    Integrable (fun z ↦ Bidegree.density 1 (evaluate U (lineHomeo z) (onForms U s u))) ∧
      (∫ z, Bidegree.density 1 (evaluate U (lineHomeo z) (onForms U s u))) = 0 := by
  simp_rw [primitive_partial]
  apply wirtinger_integral hu
  simp only [Function.comp_def,primitive_at]
  exact hc.comp_left (g := letterDensity s) (map_zero _)

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
