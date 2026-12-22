module

public import ANNS.ChapterIII.MetricEnergyIncrement
public import ANNS.ChapterIII.MetricBallLimit
public import ANNS.ChapterIII.SingularMassLift

/-! # ANNS III.2.113. Passing the Dolbeault estimate to a singular metric by minimal solutions -/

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

variable {a : ℕ → P.Metric} {s : P.SingularMetric} (ha : IncreasesTo g a s)

/-- Any uniform solvability estimate for increasing line metrics passes to the
limit. No curvature or completeness condition is needed for this implication. -/
theorem increasing_solution {C : ℝ} {u : L2Forms g (a 0) p (q+1)}
    {v : ∀ i,L2Forms g (a i) p (q+1)}
    (hu : ∀ i,lowerL2 g (ha.mono (Nat.zero_le i)) p (q+1) (v i) = u)
    (hs : ∀ i, ∃ y,(y,v i) ∈ (dolbeault g (a i) p q).graph ∧ ‖y‖ ^ 2 ≤ C) :
    ∃ f,(f,u) ∈ (dolbeault g (a 0) p q).graph ∧
      Integrable (singularMass g (a 0) s f) (dV g) ∧
      (∫ x,singularMass g (a 0) s f x ∂dV g) ≤ C := by
  choose y hy hz hb using fun i ↦ least_orthogonal (dolbeault_closed g (a i) p q) (hs i)
  let z := fun i ↦ lowerL2 g (ha.mono (Nat.zero_le i)) p q (y i)
  have hd (i j : ℕ) (hij : i ≤ j) : dist (z j) (z i) ^ 2 ≤ ‖y j‖ ^ 2 - ‖y i‖ ^ 2 := by
    have he : lowerL2 g (ha.mono hij) p (q+1) (v j) = v i := by
      apply lowerL2_injective g (ha.mono (Nat.zero_le i))
      rw [lowerL2_trans,hu,hu]
    exact metric_increment g (ha.mono (Nat.zero_le i)) (ha.mono hij) he (hy i) (hz i) (hy j)
  obtain ⟨f,hf⟩ := energy_limit (f := z) (a := fun i ↦ ‖y i‖ ^ 2) hb hd
  refine ⟨f,closed_limit g (x := z) ?_ hf,
    singular_limit g ha (lift_all g ha (u := y) hf hb)⟩
  intro i
  rw [← hu i]
  exact (lowerL2_graph g (ha.mono (Nat.zero_le i)) _ _).mpr (hy i)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
