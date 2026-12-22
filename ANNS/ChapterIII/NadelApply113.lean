module

public import ANNS.ChapterIII.NadelCompactMass

/-! # ANNS III.2.134. Application of III.2.113 to a compactly supported top form -/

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


theorem solve_cutoff {s : P.SingularMetric} {ρ ε : X → ℝ}
    (hc : g.Complete) (hg : g.Kahler) (he : Fundamental.Metric.PshExhaustion A ρ)
    (hε : Continuous ε) (hp : ∀ y,0 < ε y) (hs : SingularLower g s ε)
    (reg : RegularizationInput g s ε) (v : Tests P n 0)
    (hm : Integrable (fieldMass g h s (testField g h (testD P n 0 v))) (dV g)) :
    ∃ f : ∀ x,Fibre g h n 0 x, Solves187 g h s ε (testField g h (testD P n 0 v)) f ∧
      ∀ (d : P.Inside ⊤) (i : Slot d.val.dim 1 n 0),
        ∃ F : H d.val.dim → ℂ, AnalyticOnNhd ℂ F d.val.domain ∧
          F =ᵐ[volume.restrict (d.val.domain : Set _)]
            fieldCoeff g h d (fun x ↦ testField g h v x - f x) i := by
  obtain ⟨a,δ,ha⟩ := reg hg ⟨ρ,he⟩ hε hp hs
  have hw := (represents_test g h (testD P n 0 v)).coefficients g h
  obtain ⟨f,hf⟩ := theorem_2_113 g h hg he hε hp hs hw (closed_testD g h v) hm
    (fieldMass_test_div g h hε hp _ hm) reg
  exact ⟨f,hf,analytic_discrepancy g h hc ha.increases hf.1 hf.2.2.1 v hf.2.1⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry