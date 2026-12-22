module

public import ANNS.ChapterIII.BoundedDefect

/-! # ANNS III.2.113. A fixed square integrable section and a uniformly bounded local error -/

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

variable {w : ℕ → X → ℝ} {M : ℝ}
    (hw : ∀ i,WindowBound (w i) M)

omit [T2Space X] [SigmaCompactSpace X] in
theorem window_tendsto {μ : Measure X} (H : ∀ i,WindowBound (w i) M)
    (ht : ∀ᵐ x ∂μ,Tendsto (fun i ↦ w i x) atTop (𝓝 0))
    {a : X → ℝ} (ha : Integrable a μ) (hn : ∀ x,0 ≤ a x) :
    Tendsto (fun i ↦ ∫ x,w i x * a x ∂μ) atTop (𝓝 0) := by
  have hz : ∀ᵐ x ∂μ,Tendsto (fun i ↦ w i x * a x) atTop (𝓝 ((0 : X → ℝ) x)) := by
    filter_upwards [ht] with x hx
    simpa only [zero_mul,Pi.zero_apply] using hx.mul (tendsto_const_nhds (x := a x))
  have hl := tendsto_integral_of_dominated_convergence (fun x ↦ M * a x)
    (fun i ↦ ((H i).integrable ha hn).aestronglyMeasurable) (ha.const_mul M)
    (fun i ↦ Eventually.of_forall (dominated_product
      (fun x ↦ ⟨(H i).nonneg x,(H i).le x⟩) hn)) hz
  simpa only [Pi.zero_apply,integral_zero] using hl

include hw in
theorem defect_fixed (ht : ∀ᵐ x ∂dV g,Tendsto (fun i ↦ w i x) atTop (𝓝 0))
    (u : L2Forms g h p q) :
    Tendsto (fun i ↦ defect g h (w i) u) atTop (𝓝 0) :=
  window_tendsto hw ht (Represents.square g h (sectionOf_rep g h u)).1 (fun _ ↦ sq_nonneg _)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
