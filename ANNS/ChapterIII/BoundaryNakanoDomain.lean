module

public import ANNS.ChapterIII.CurvatureFatou

/-! # ANNS III.2.107. The bottom antiholomorphic degree requires only the graph of the forward derivative -/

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

open DisplayProbe DisplayProbe.ChernPart

theorem smooth_approximation (hc : g.Complete)
    {u : L2Forms g h p q} {v : L2Forms g h p (q+1)}
    (hv : (u,v) ∈ (dolbeault g h p q).graph) :
    ∃ a : ℕ → Tests P p q, Tendsto (fun i ↦ embed g h p q (a i)) atTop (𝓝 u) ∧
      Tendsto (fun i ↦ embed g h p (q+1) (testD P p q (a i))) atTop (𝓝 v) :=
  (dolbeaultPair g h p q).approximate
    ((chern_graph (antiholomorphic g h p q) hc u v).mp hv)

theorem charge_bottom (hg : g.Kahler) (a : Tests P p 0) :
    (∫ x,charge g h a x ∂dV g) ≤ ‖embed g h p 1 (testD P p 0 a)‖ ^ 2 := by
  have e := estimate_real g h hg (test_compact a)
  have hz : l2Norm g h 0 = 0 := by
    simp only [l2Norm,l2,point_zero,integral_zero,Complex.zero_re,Real.sqrt_zero]
  rw [antiDag_zero g h (test_degree a),hz,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] at e
  rw [embed_norm_sq]
  exact e

theorem formula_178_bottom (hc : g.Complete) (hg : g.Kahler) (hb : Bounds g h p 0 (fun _ ↦ 0))
    {u : L2Forms g h p 0} {v : L2Forms g h p 1}
    (hv : (u,v) ∈ (dolbeault g h p 0).graph) :
    Integrable (nakanoDensity g h u) (dV g) ∧
      (∫ x,nakanoDensity g h u x ∂dV g) ≤ ‖v‖ ^ 2 := by
  obtain ⟨a,ha,ht⟩ := smooth_approximation g h hc hv
  exact nakano_fatou g h hb ha (ht.norm.pow 2) (fun i ↦ charge_bottom g h hg (a i))

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
