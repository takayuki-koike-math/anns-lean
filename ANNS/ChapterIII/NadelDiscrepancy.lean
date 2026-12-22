module

public import ANNS.ChapterIII.NadelTestEquation

/-! # ANNS III.2.134. Analyticity of the difference with a singular-metric solution -/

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


omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem transferField_test (k : P.Metric) (v : Tests P p q) :
    transferField g h k (testField g h v) = testField g k v := by
  funext x
  exact lineFibre_apply g h k v x

theorem analytic_discrepancy (hc : g.Complete)
    {s : P.SingularMetric} {a : ℕ → P.Metric} (ha : IncreasesTo g a s)
    {f : ∀ x,Fibre g h p 0 x} (hf : MeasurableCoefficients g h f)
    (hm : Integrable (fieldMass g h s f) (dV g)) (v : Tests P p 0)
    (he : WeakDerivative g h f (testField g h (testD P p 0 v)))
    (d : P.Inside ⊤) (i : Slot d.val.dim 1 p 0) :
    ∃ F : H d.val.dim → ℂ, AnalyticOnNhd ℂ F d.val.domain ∧
      F =ᵐ[volume.restrict (d.val.domain : Set _)]
        fieldCoeff g h d (fun x ↦ testField g h v x - f x) i := by
  obtain ⟨u,hu,_⟩ := realize_current g h ha hf hm
  have hr := (represents_test g (a 0) v).sub g (a 0) hu
  have hw := ((weak_test g h v).diff g h he).transfer g h (a 0)
  have ht : transferField g h (a 0) (fun x ↦ testField g h v x - f x) =
      (fun x ↦ testField g (a 0) v x - transferField g h (a 0) f x) := by
    rw [← transferField_test g h (a 0) v]
    funext x
    exact map_sub _ _ _
  rw [← transferField_coeff g h (a 0),ht]
  rw [ht] at hw
  exact hr.analytic_coeff g (a 0) hc hw d i

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry