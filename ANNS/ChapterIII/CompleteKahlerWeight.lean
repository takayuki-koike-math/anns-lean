module

public import ANNS.ChapterIII.CompleteKahlerExistence
public import ANNS.ChapterIII.InverseCurvatureWeight
public import ANNS.ChapterIII.VariableCurvatureWeight

/-! # ANNS III.2.108. Weights tending to zero at infinity, the inverse curvature cost and minimum-norm solutions -/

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

variable (hc : g.Complete) (hg : g.Kahler)
    {u : L2Forms g h p (q+1)} {ρ : X → ℝ}

include hc hg

/-- The estimate in (181), with the general cost as well as a scalar bound. -/
theorem cost_181 (hρ : Cost g h u ρ) (v : (dolbeault g h p q).adjoint.domain)
    (hv : v.val ∈ (dolbeault g h p (q+1)).ker) :
    ‖⟪v.val,u⟫_ℂ‖ ≤ Real.sqrt (∫ x,ρ x ∂dV g) * ‖(dolbeault g h p q).adjoint v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (integral_nonneg hρ.nonneg),norm_inner_symm]
  exact ingredient_181 g h hg (core_of_complete g h hc p q) hρ v hv

theorem formula_181 {c : X → ℝ} (hp : ∀ x, 0 < c x) (hb : Bounds g h p (q+1) c)
    (hi : Integrable (weight g h c u) (dV g))
    (v : (dolbeault g h p q).adjoint.domain) (hv : v.val ∈ (dolbeault g h p (q+1)).ker) :
    ‖⟪v.val,u⟫_ℂ‖ ≤
      Real.sqrt (∫ x,weight g h c u x ∂dV g) * ‖(dolbeault g h p q).adjoint v‖ :=
  cost_181 g h hc hg (weight_cost g h u hp hb hi) v hv

/-- Remark III.2.108. Only positivity and integrability of the actual
quotient are needed here. The statement applies in particular to continuous c. -/
theorem remark_2_108 {c : X → ℝ} (hp : ∀ x, 0 < c x) (hb : Bounds g h p (q+1) c)
    (hu : u ∈ (dolbeault g h p (q+1)).ker)
    (hi : Integrable (weight g h c u) (dV g)) :
    ∃ f, (f,u) ∈ (dolbeault g h p q).graph ∧ ‖f‖ ^ 2 ≤ ∫ x,weight g h c u x ∂dV g :=
  weighted_of_core g h hg (core_of_complete g h hc p q) hu (weight_cost g h u hp hb hi)

theorem minimal_solution (hu : u ∈ (dolbeault g h p (q+1)).ker) (hρ : Cost g h u ρ) :
    ∃! f, (f,u) ∈ (dolbeault g h p q).graph ∧ ‖f‖ ^ 2 ≤ (∫ x,ρ x ∂dV g) ∧
      ∀ w, (w,u) ∈ (dolbeault g h p q).graph → ‖f‖ ≤ ‖w‖ :=
  minimal_of_core g h hg (core_of_complete g h hc p q) hu hρ

theorem inverse_solution (hp : PositiveA g h p (q+1))
    (hu : u ∈ (dolbeault g h p (q+1)).ker)
    (hi : Integrable (inverseWeight g h hp u) (dV g)) :
    ∃! f, (f,u) ∈ (dolbeault g h p q).graph ∧
      ‖f‖ ^ 2 ≤ (∫ x,inverseWeight g h hp u x ∂dV g) ∧
      ∀ w, (w,u) ∈ (dolbeault g h p q).graph → ‖f‖ ≤ ‖w‖ :=
  minimal_solution g h hc hg hu (inverse_cost g h u hp hi)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
