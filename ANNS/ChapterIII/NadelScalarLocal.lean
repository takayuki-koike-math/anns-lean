module

public import ANNS.ChapterIII.NadelGraphSheaf
public import ANNS.ChapterIII.NadelNearChart
public import ANNS.ChapterIII.MultiplierFrameGluing

/-! # ANNS III.2.135. The scalar local norm in a line frame and the multiplier ideal -/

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


def ScalarMass (s : P.SingularMetric) (C : X → ℂ) (y : X) : ℝ :=
  bundleWeight h s y * ‖C y‖ ^ 2

omit [T2Space X] in
theorem scalar_near (s : P.SingularMetric) (hc : AEMeasurable C (dV g)) :
    Near (dV g) (s.rebase h).extended C x ↔
      IntegrableAtFilter (ScalarMass h s C) (𝓝 x) (dV g) := by
  have hm : AEStronglyMeasurable (ScalarMass h s C) (dV g) :=
    (bundleWeight_measurable g h s).aestronglyMeasurable.mul
      (hc.norm.pow_const 2).aestronglyMeasurable
  have he : WeightedIntegral.density C (s.rebase h).extended =
      fun y => ENNReal.ofReal (ScalarMass h s C y) := by
    funext y
    rw [WeightedIntegral.density,SingularMetric.extended,← EReal.coe_neg,EReal.exp_coe,
      ScalarMass,bundleWeight,mul_comm,ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [near_iff]
  simp only [he,IntegrableAtFilter]
  refine exists_congr fun S => and_congr_right fun _ => ?_
  exact (hasFiniteIntegral_iff_ofReal (f := ScalarMass h s C)
    (μ := (dV g).restrict S) (ae_of_all _ fun y =>
      mul_nonneg (bundleWeight_pos h s y).le (sq_nonneg _))).symm.trans
        (and_iff_right (hm.restrict (s := S))).symm

omit [T2Space X] in
theorem frame_near (s : P.SingularMetric) (hc : AEMeasurable C (dV g))
    (hx : x ∈ d.base) :
    Near (dV g) (fun y => (s.weight d y : EReal)) C x ↔
      IntegrableAtFilter (ScalarMass h s C) (𝓝 x) (dV g) := by
  rw [← scalar_near g h s hc]
  apply shift_continuous ((s.rebase h).reference_continuous d hx)
  filter_upwards [d.base.isOpen.mem_nhds hx] with y hy
  rw [← s.rebase_weight d h hy]
  exact EReal.coe_add _ _

omit [T2Space X] in
theorem scalar_in_chart (s : P.SingularMetric) (hc : AEMeasurable C (dV g))
    (hx : x ∈ d.base) :
    Near MeasureTheory.volume ((fun y => (s.weight d y : EReal)) ∘ d.e.symm)
        (C ∘ d.e.symm) (d.e x) ↔
      IntegrableAtFilter (ScalarMass h s C) (𝓝 x) (dV g) :=
  (near_in_chart g d.admitted (d.source hx)).symm.trans (frame_near g h s hc hx)


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
