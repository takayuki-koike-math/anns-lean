module

public import ANNS.ChapterIII.IntrinsicHermitian
public import ANNS.ChapterIII.UniformFibreMetric

/-! # ANNS III.2.107. The real metric of (139) as a smooth family of continuous bilinear maps -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 65536
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace Fundamental

open Atlas Atlas.Pure
variable {A : Atlas X} (h : A.Pure n) {c d : OpenPartialHomeomorph X (H n)} {z : H n} {x : X}

variable {h}

open Manifold Bundle Bornology
open scoped Bundle InnerProductSpace

namespace Metric

variable (a : Metric h)
local notation "T" => 𝓘(ℝ,H n)

theorem g_left (M : Mat n) (c : ℝ) (u v : H n) : OneOne.g M (c • u) v = c * OneOne.g M u v := by
  rw [g_eq,g_eq,← Complex.coe_smul,h_left,Complex.re_ofReal_mul]
  ring

theorem g_right (M : Mat n) (c : ℝ) (u v : H n) : OneOne.g M u (c • v) = c * OneOne.g M u v := by
  rw [g_eq,g_eq,← Complex.coe_smul,h_right,conj_ofReal,Complex.re_ofReal_mul]
  ring

def realMatrix (M : Mat n) : H n →L[ℝ] H n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u ↦ LinearMap.toContinuousLinearMap {
      toFun := OneOne.g M u
      map_add' := fun v w ↦ by simp only [g_eq,h_add_right,add_re,mul_add]
      map_smul' := fun c v ↦ g_right M c u v }
    map_add' := fun v w ↦ by
      ext u
      change OneOne.g M (v+w) u = OneOne.g M v u + OneOne.g M w u
      simp only [g_eq,h_add_left,add_re,mul_add]
    map_smul' := fun c v ↦ by
      ext u
      exact g_left M c v u }

open FiberHodge

def realLinear (n : ℕ) : Entries n →L[ℝ] H n →L[ℝ] H n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M ↦ realMatrix (Matrix.of M)
    map_add' := fun M N ↦ by
      ext u v
      change OneOne.g (Matrix.of M + Matrix.of N) u v =
        OneOne.g (Matrix.of M) u v + OneOne.g (Matrix.of N) u v
      simp only [g_eq,h_matrix,Matrix.add_mulVec,dotProduct_add,add_re,mul_add]
    map_smul' := fun c M ↦ by
      ext u v
      change OneOne.g ((c : ℂ) • Matrix.of M) u v = c * OneOne.g (Matrix.of M) u v
      rw [g_eq,g_eq,h_matrix,h_matrix,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
        Complex.re_ofReal_mul]
      ring }

theorem real_smooth (hc : A.Admits ⟨n,c⟩) (hz : z ∈ c.target) :
    ContDiffAt ℝ ∞ (fun w ↦ realMatrix (h.matrixIn a.val c w)) z := by
  have he : SmoothAt (h.matrixIn a.val c) z := a.property.2 c hc z hz
  have hc' : ContDiff ℝ ∞ (realLinear n) := ContinuousLinearMap.contDiff (𝕜 := ℝ)
    (E := Entries n) (F := H n →L[ℝ] H n →L[ℝ] ℝ) (realLinear n)
  exact hc'.contDiffAt.comp z he.coord

end Metric

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
