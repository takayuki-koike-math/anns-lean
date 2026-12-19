module

public import ANNS.ChapterIII.IncreasingSequence

/-! # ANNS III.2.113. Localized curvature errors as weighted square integrals -/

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

/-- A bounded continuous weight with an explicit upper bound. -/
structure WindowBound (w : X → ℝ) (M : ℝ) : Prop where
  continuous : Continuous w
  nonneg : ∀ x,0 ≤ w x
  le : ∀ x,w x ≤ M
  bound : 0 ≤ M

variable {w : X → ℝ} {M : ℝ} (hw : WindowBound w M)

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem dominated_product {a : X → ℝ}
    (h : ∀ x, w x ∈ Set.Icc 0 M) (ha : ∀ x,0 ≤ a x) (x : X) :
    ‖w x * a x‖ ≤ M * a x := by
  rw [Real.norm_of_nonneg (mul_nonneg (h x).1 (ha x))]
  exact mul_le_mul_of_nonneg_right (h x).2 (ha x)

include hw in
omit [SigmaCompactSpace X] [T2Space X] in
theorem WindowBound.integrable {a : X → ℝ} {μ : Measure X}
    (ha : Integrable a μ) (hn : ∀ x,0 ≤ a x) :
    Integrable (fun x ↦ w x * a x) μ := by
  exact (ha.const_mul M).mono'
    (hw.continuous.aestronglyMeasurable.mul ha.aestronglyMeasurable)
    (Eventually.of_forall (dominated_product (fun x ↦ ⟨hw.nonneg x,hw.le x⟩) hn))

def defect (w : X → ℝ) (u : L2Forms g h p q) : ℝ :=
  ∫ x,w x * ‖sectionOf g h u x‖ ^ 2 ∂dV g

include hw in
theorem WindowBound.defect_integrable (u : L2Forms g h p q) :
    Integrable (fun x ↦ w x * ‖sectionOf g h u x‖ ^ 2) (dV g) :=
  hw.integrable (Represents.square g h (sectionOf_rep g h u)).1 (fun _ ↦ sq_nonneg _)

include hw in
theorem WindowBound.defect_nonneg (u : L2Forms g h p q) : 0 ≤ defect g h w u :=
  integral_nonneg fun x ↦ mul_nonneg (hw.nonneg x) (sq_nonneg _)

theorem defect_test (v : Tests P p q) :
    defect g h w (embed g h p q v) = ∫ x,w x * ‖atFibre g h p q x v‖ ^ 2 ∂dV g := by
  refine integral_congr_ae ?_
  filter_upwards [sectionOf_test g h v] with x hx
  rw [hx]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
