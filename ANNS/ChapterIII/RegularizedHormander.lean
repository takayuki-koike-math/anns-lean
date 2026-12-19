module

public import ANNS.ChapterIII.RegularizedEstimate

/-! # ANNS III.2.113. The sharp singular estimate under the regularization and complete metric hypotheses -/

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

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

variable {s : P.SingularMetric} {ε : X → ℝ} {a : ℕ → P.Metric} {δ : ℕ → X → ℝ}
    {u : L2Forms g (a 0) n (q+1)}
    (ha : Regularizes g s ε a δ) (hε : ∀ x,0 < ε x)
    (hu : u ∈ (dolbeault g (a 0) n (q+1)).ker)
    (hm : Integrable (singularMass g (a 0) s u) (dV g))
    (hi : Integrable (fun x ↦ singularMass g (a 0) s u x / degreeFactor (q+1) ε x) (dV g))

include ha hε hu hm hi in
/-- Equation (187) for any smooth regularizing family, including the
case of nonuniform convergence of the curvature error on compacta. -/
theorem solve_regularized (hg : g.Kahler)
    (hc : ∃ G : Fundamental.Metric b, G.Complete ∧ G.Kahler) :
    ∃ f,(f,u) ∈ (dolbeault g (a 0) n q).graph ∧
      Integrable (singularMass g (a 0) s f) (dV g) ∧
      (∫ x,singularMass g (a 0) s f x ∂dV g) ≤
        ∫ x,singularMass g (a 0) s u x / degreeFactor (q+1) ε x ∂dV g := by
  choose v hv using lift_mass g ha.increases hm
  refine increasing_solution g ha.increases hv (fun j ↦ ?_)
  obtain ⟨G,hG,hg'⟩ := hc
  apply pass_complete_bound g (a j) (g.approximable G hg hg' hG)
    (integral_nonneg fun x ↦ div_nonneg (singularMass_nonnegative g (a 0) s u x)
      (degreeFactor_pos q hε x).le)
  intro F hc' hF he t
  have hb := (regularizedEstimate g ha hε hu hm hi hv F he j).remove_cutoff hF hc' t
  rw [integral_div g F] at hb
  exact hb

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
