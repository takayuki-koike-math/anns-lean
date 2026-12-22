module

public import ANNS.ChapterIII.DolbeaultJointCore
public import ANNS.ChapterIII.ClosedKernelEstimate

/-! # ANNS III.2.107. Uniform solutions from graph approximation, with the exact norm bound -/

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

theorem uniform_on_kernel (hg : g.Kahler) (hd : Core g h p q)
    {c : ℝ} (hb : Bounds g h p (q+1) (fun _ ↦ c))
    (v : (dolbeault g h p q).adjoint.domain) (hv : v.val ∈ (dolbeault g h p (q+1)).ker) :
    c * ‖v.val‖ ^ 2 ≤ ‖(dolbeault g h p q).adjoint v‖ ^ 2 := by
  simpa only [one_mul] using core_estimate g h hd (fun x ↦ c * ‖x‖ ^ 2)
    (continuous_const.mul (continuous_id.norm.pow 2)) 1
    (fun a ↦ by rw [one_mul]; exact constant_test g h hg hb a) v hv

theorem uniform_of_core (hg : g.Kahler) (hd : Core g h p q)
    {c : ℝ} (hc : 0 < c) (hb : Bounds g h p (q+1) (fun _ ↦ c))
    (u : L2Forms g h p (q+1)) (hu : u ∈ (dolbeault g h p (q+1)).ker) :
    ∃ f, (f,u) ∈ (dolbeault g h p q).graph ∧ ‖f‖ ^ 2 ≤ c⁻¹ * ‖u‖ ^ 2 :=
  solve_uniform (dolbeault_dense g h _ _) (dolbeault_closed g h _ _) (dolbeault_closed g h _ _)
    (dolbeault_complex g h p q) hu hc (uniform_on_kernel g h hg hd hb)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
