module

public import ANNS.ChapterIII.CurvatureCost

/-! # ANNS III.2.108. Variable lower bounds, with no uniform lower bound at infinity -/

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


open Finset
variable {u v : L2Forms g h p q} {f w : (x : X) → Fibre g h p q x}

/-- The scalar density in (181). -/
def weight (c : X → ℝ) (u : L2Forms g h p q) (x : X) : ℝ :=
  ‖sectionOf g h u x‖ ^ 2 / c x

theorem weight_congr {c : X → ℝ} (hf : Represents g h u f) :
    weight g h c u =ᵐ[dV g] fun x ↦ ‖f x‖ ^ 2 / c x := by
  filter_upwards [(represents_eq_iff g h (sectionOf_rep g h u) hf).mp rfl] with x hx
  rw [weight,hx]

/-- It suffices for the quotient to be integrable. No regularity of c is
needed for this formulation. -/
theorem weight_cost (u : L2Forms g h p q) {c : X → ℝ} (hc : ∀ x, 0 < c x)
    (he : Bounds g h p q c) (hi : Integrable (weight g h c u) (dV g)) :
    Cost g h u (weight g h c u) := by
  have hl (a : Tests P p q) (x : X) :
      c x * ‖atFibre g h p q x a‖ ^ 2 ≤ charge g h a x := by
    rw [atFibre_norm_sq]
    exact bounds_apply g h he (test_degree a) _
  refine ⟨fun x ↦ div_nonneg (sq_nonneg _) (hc x).le,hi,
    fun a x ↦ (mul_nonneg (hc x).le (sq_nonneg _)).trans (hl a x),fun a ↦ ?_⟩
  apply ae_of_all
  intro x
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
  rw [mul_pow,weight,div_mul_eq_mul_div,le_div_iff₀ (hc x),mul_assoc,mul_comm _ (c x)]
  exact mul_le_mul_of_nonneg_left (hl a x) (sq_nonneg _)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
