module

public import ANNS.ChapterIII.DefectComparison
public import ANNS.ChapterIII.ProjectionDecrement
public import ANNS.ChapterIII.DefectAtFixedStage
public import ANNS.ChapterIII.DefectSandwich

/-! # ANNS III.2.113. Vanishing curvature errors against moving projections, without uniform convergence -/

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

variable {h k l} {e : Lighter h k} {f : Lighter h l} (d : Lighter k l)
    {v : Tests P p (q+1)} {u : L2Forms g k p (q+1)} {z : L2Forms g l p (q+1)}

include d in
theorem Projects.defect_bound (hu : Projects g e v u) (hz : Projects g f v z)
    {w : X → ℝ} {M : ℝ} (hw : WindowBound w M) :
    defect g l w z ≤ 2 * defect g k w u + 2 * M * (‖u‖ ^ 2 - ‖z‖ ^ 2) := by
  rw [← hu.decrement g d hz]
  have hn := mul_nonneg hw.bound (sub_nonneg.mpr
    (pow_le_pow_left₀ (norm_nonneg _) (norm_lowerL2 g d z) 2))
  linarith only [defect_lower g hw d z,defect_compare g k hw (lowerL2 g d _ _ z) u,hn]

theorem projection_error {a : ℕ → P.Metric}
    (ha : ∀ ⦃i j : ℕ⦄,i ≤ j → Lighter (a i) (a j)) {e : ∀ i,Lighter h (a i)}
    {u : ∀ i,L2Forms g (a i) p (q+1)} (hu : ∀ i,Projects g (e i) v (u i))
    {w : ℕ → X → ℝ} {M : ℝ} (hw : ∀ i,WindowBound (w i) M)
    (ht : ∀ᵐ x ∂dV g,Tendsto (fun i ↦ w i x) atTop (𝓝 0)) :
    Tendsto (fun i ↦ defect g (a i) (w i) (u i)) atTop (𝓝 0) :=
  decrement_squeeze (a := fun i ↦ ‖u i‖ ^ 2)
    (r := fun j i ↦ defect g (a j) (w i) (u j)) (2*M)
    (fun i j hij ↦ (hu i).decreases g (ha hij) (hu j)) (fun _ ↦ sq_nonneg _)
    (fun i ↦ (hw i).defect_nonneg g (a i) (u i))
    (fun j i hji ↦ (hu j).defect_bound g (ha hji) (hu i) (hw i))
    (fun j ↦ defect_fixed g (a j) hw ht (u j))

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
