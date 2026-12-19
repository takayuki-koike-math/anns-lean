module

public import ANNS.ChapterIII.IncreasingSequence
public import ANNS.ChapterIII.LiftToHeavierMetric
public import ANNS.ChapterIII.FatouQuadratic

/-! # ANNS III.2.113. Square integrability for a monotone limit of metrics -/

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

theorem lift_mass {u : L2Forms g (a 0) p q}
    (hi : Integrable (singularMass g (a 0) s u) (dV g)) (i : ℕ) :
    ∃ v,lowerL2 g (ha.mono (Nat.zero_le i)) p q v = u := by
  apply lift_exists
  have hm : AEStronglyMeasurable (scaledMass g (a 0) (a i) u) (dV g) :=
    ((ratio_cont (a 0) (a i)).aestronglyMeasurable (μ := dV g)).mul
    (Represents.square g (a 0) (sectionOf_rep g (a 0) u)).1.aestronglyMeasurable
  apply hi.mono' hm
  filter_upwards [ha.below g i] with x hx
  rw [Real.norm_of_nonneg (scaledMass_nonnegative g _ _ _ x)]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

theorem singular_limit {u : L2Forms g (a 0) p q} {C : ℝ}
    (hb : ∀ i,∃ v,lowerL2 g (ha.mono (Nat.zero_le i)) p q v = u ∧ ‖v‖ ^ 2 ≤ C) :
    Integrable (singularMass g (a 0) s u) (dV g) ∧
      (∫ x,singularMass g (a 0) s u x ∂dV g) ≤ C := by
  apply fatou_limit (F := fun i ↦ scaledMass g (a 0) (a i) u)
    (D := fun _ ↦ C) _ (fun i ↦ scaledMass_nonnegative g _ _ _) _ _ tendsto_const_nhds
  · intro i
    obtain ⟨v,hv,_⟩ := hb i
    rw [← hv]
    exact (scaledMass_of_lower g (ha.mono (Nat.zero_le i)) v).1
  · filter_upwards [ha.limit] with x hx
    exact hx.mul tendsto_const_nhds
  · intro i
    obtain ⟨v,hv,hc⟩ := hb i
    rw [← hv]
    exact (scaledMass_of_lower g (ha.mono (Nat.zero_le i)) v).2.trans_le hc

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
