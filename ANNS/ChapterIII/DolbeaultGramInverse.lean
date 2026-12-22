module

public import ANNS.ChapterIII.DolbeaultGramDensity

/-! # ANNS III.2.120. Nonsingularity from positivity on columns, including empty bidegrees -/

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


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

open scoped ENNReal
set_option maxHeartbeats 2100000

open FormTopology Dolbeault
variable [CompactSpace X] (D : Cover P) (p q : ℕ)

namespace DisplayProbe.LaplaceChart
open LocalDolbeault TensorProduct ANNS.EllipticLocal
variable {p q} (a : P.Inside ⊤) (l : Slot a.val.dim r p q) (φ : Bidegree.Test a.val.domain)
omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

omit [CompactSpace X]
open AnalyticGeometry.Integration.Restriction
open scoped ComplexConjugate
variable {y : Paired.Model a.val.dim}

omit [T2Space X]

theorem gram_zero (hy : y ∈ Domain a) {u : Rows a p q → ℂ}
    (he : gram g h a p q y *ᵥ u = 0) : u = 0 := by
  let z := Paired.join a.val.dim y
  have hz : z ∈ a.val.domain := hy
  have hn : weight g a y ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (factor_pos g a.val.admitted hz.1).ne'
  have hi (i : Rows a p q) :
      entry g h a z (letter a i) (field a (conj u)) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hn
    rw [show z = Paired.join a.val.dim y from rfl,← gram_field,starRingEnd_self_apply,he,Pi.zero_apply]
  have hf : field a (conj u) = 0 := by
    by_contra hne
    have hp : 0 < entry g h a z (field a (conj u)) (field a (conj u)) :=
      fiber_pos ((a.val.baseMetric g).pos z hz) (h.eval_posDef a.val ⟨z,hz⟩) hne
    apply hp.ne'
    conv_lhs => arg 1; unfold field
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,hi,smul_zero,
      Finset.sum_const_zero]
  have hz' : conj u = 0 := by
    funext i
    rw [← field_coord a (conj u) i,hf,map_zero,Pi.zero_apply]
  simpa using congrArg (conj : (Rows a p q → ℂ) → _) hz'

theorem gram_unit (p q : ℕ) (hy : y ∈ Domain a) : IsUnit (gram g h a p q y) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v he
  exact sub_eq_zero.mp (gram_zero g h a hy (by rw [Matrix.mulVec_sub,he,sub_self]))

theorem inverse_smooth (p q : ℕ) (hy : y ∈ Domain a) :
    SmoothAt (fun y ↦ (gram g h a p q y)⁻¹) y :=
  (gram_smooth g h a p q hy).inv
    ((Matrix.isUnit_iff_isUnit_det _).mp (gram_unit g h a p q hy)).ne_zero

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
