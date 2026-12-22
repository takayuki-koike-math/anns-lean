module

public import ANNS.ChapterIII.DolbeaultJointCore
public import ANNS.ChapterIII.ClosedKernelEstimate
public import ANNS.ChapterIII.VariableCurvatureWeight
public import ANNS.ChapterIII.InverseCurvatureWeight

/-! # ANNS III.2.108. Weighted adjoint bound and the unique minimal solution from graph approximation -/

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

variable {u : L2Forms g h p (q+1)} {ρ : X → ℝ}

theorem ingredient_181 (hg : g.Kahler) (hd : Core g h p q) (hc : Cost g h u ρ)
    (v : (dolbeault g h p q).adjoint.domain) (hv : v.val ∈ (dolbeault g h p (q+1)).ker) :
    ‖⟪u,v.val⟫_ℂ‖ ^ 2 ≤ (∫ x,ρ x ∂dV g) * ‖(dolbeault g h p q).adjoint v‖ ^ 2 :=
  core_estimate g h hd (fun w ↦ ‖⟪u,w⟫_ℂ‖ ^ 2)
    ((continuous_const.inner continuous_id).norm.pow 2) _ (cost_estimate g h hg hc) v hv

theorem weighted_of_core (hg : g.Kahler) (hd : Core g h p q)
    (hu : u ∈ (dolbeault g h p (q+1)).ker) (hc : Cost g h u ρ) :
    ∃ f, (f,u) ∈ (dolbeault g h p q).graph ∧ ‖f‖ ^ 2 ≤ ∫ x,ρ x ∂dV g :=
  solve_weighted (dolbeault_dense g h _ _) (dolbeault_closed g h _ _) (dolbeault_closed g h _ _)
    (dolbeault_complex g h p q) hu (integral_nonneg hc.nonneg) (ingredient_181 g h hg hd hc)

theorem minimal_of_core (hg : g.Kahler) (hd : Core g h p q)
    (hu : u ∈ (dolbeault g h p (q+1)).ker) (hc : Cost g h u ρ) :
    ∃! f, (f,u) ∈ (dolbeault g h p q).graph ∧ ‖f‖ ^ 2 ≤ (∫ x,ρ x ∂dV g) ∧
      ∀ w, (w,u) ∈ (dolbeault g h p q).graph → ‖f‖ ≤ ‖w‖ := by
  obtain ⟨v,hv,hn⟩ := weighted_of_core g h hg hd hu hc
  obtain ⟨f,⟨hf,hf',hm⟩,he⟩ := project_solution (dolbeault_closed g h _ _) hv
  exact ⟨f,⟨hf,(pow_le_pow_left₀ (norm_nonneg _) hf' 2).trans hn,hm⟩,
    fun w hw ↦ he w ⟨hw.1,hw.2.2 v hv,hw.2.2⟩⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
