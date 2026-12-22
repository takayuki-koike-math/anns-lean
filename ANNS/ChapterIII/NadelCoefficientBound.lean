module

public import ANNS.ChapterIII.NadelScalarLocal

/-! # ANNS III.2.135. Estimating the local weighted norm of a coefficient in fixed coordinates -/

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

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {v : X → ℝ} {w : ∀ x,Fibre g h n (q+1) x}
open L2Existence
open scoped LinearPMap

open DisplayProbe
open LocalDolbeault Positivity TensorProduct
variable {S : Set X} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}


variable {w' : ∀ x,Fibre g h p q x}
open scoped ENNReal


open _root_.ANNS.ChapterIII.ComplexGeometry.Multiplier
variable {C D : X → ℂ} {d : P.Display}


def liftCoeff (d : P.Display) (F : H d.dim → ℂ) : X → ℂ :=
  (d.base : Set X).indicator (F ∘ d.e)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem lift_at (d : P.Display) (F : H d.dim → ℂ) {z : H d.dim} (hz : z ∈ d.domain) :
    liftCoeff d F (d.e.symm z) = F z := by
  rw [liftCoeff,indicator_of_mem (d.from_domain hz),Function.comp_apply,d.e.right_inv hz.1]

omit [T2Space X] in
theorem lift_measurable {F : H d.dim → ℂ}
    (hf : AEMeasurable F (MeasureTheory.volume.restrict (d.domain : Set _))) :
    AEMeasurable (liftCoeff d F) (dV g) := by
  rw [liftCoeff,aemeasurable_indicator_iff d.base.isOpen.measurableSet]
  exact (hf.mono_ac (display_ac g d)).comp_aemeasurable
    ((d.e.continuousOn.mono (t := (d.base : Set X))
      (fun _ hx => d.source hx)).aemeasurable d.base.isOpen.measurableSet)

omit [T2Space X] in
theorem scalar_measurable (s : P.SingularMetric) (hc : AEMeasurable C (dV g)) :
    AEStronglyMeasurable (ScalarMass h s C) (dV g) :=
  (bundleWeight_measurable g h s).aestronglyMeasurable.mul
    (hc.norm.pow_const 2).aestronglyMeasurable

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem local_bound (hx : x ∈ d.base) (p q : ℕ) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ (f : ∀ x,Fibre g h p q x) (i : Slot d.dim 1 p q),
      ‖liftCoeff d (fieldCoeff g h ⟨d,le_top⟩ f i) y‖ ^ 2 ≤ C * ‖f y‖ ^ 2 := by
  obtain ⟨K,hK,hxK,hd⟩ := exists_compact_between (isCompact_singleton (x := d.e x))
    d.domain.isOpen (singleton_subset_iff.mpr (d.to_domain hx))
  obtain ⟨C,hC,he⟩ := field_coeff_bound g h ⟨d,le_top⟩ p q hK hd
  obtain ⟨B,hB⟩ := (hK.image_of_continuousOn
    ((factor_smooth g d.admitted).continuousOn.mono (show K ⊆ d.e.target
      from fun _ hy => (hd hy).1))).bddAbove
  refine ⟨C * B,?_⟩
  filter_upwards [d.base.isOpen.mem_nhds hx,(d.e.continuousAt (d.source hx)).preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp (hxK (mem_singleton _)))] with y hy hz f i
  rw [liftCoeff,indicator_of_mem hy,Function.comp_apply,mul_assoc]
  refine (he _ hz f i).trans (mul_le_mul_of_nonneg_left ?_ hC)
  change factor g d.e (d.e y) * ‖f (d.e.symm (d.e y))‖ ^ 2 ≤ _
  rw [d.e.left_inv (d.source hy)]
  exact mul_le_mul_of_nonneg_right (hB (mem_image_of_mem _ hz)) (sq_nonneg _)


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
