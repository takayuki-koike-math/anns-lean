module

public import ANNS.ChapterIII.BoundedDefect
public import ANNS.ChapterIII.CurvatureCost

/-! # ANNS III.2.113. A quadratic test bound allowing a scalar curvature deficit -/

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

def errorCharge (w : X → ℝ) (v : Tests P p q) (x : X) : ℝ :=
  charge g h v x + w x * ‖atFibre g h p q x v‖ ^ 2

/-- A curvature estimate for a fixed approximating metric. The two
majorants may be independent of the metric, even if its error varies. -/
structure CostWithError (u : L2Forms g h p q) (ρ m w : X → ℝ) : Prop where
  cost : Integrable ρ (dV g)
  nonneg : ∀ x,0 ≤ ρ x
  mass : Integrable m (dV g)
  positive : ∀ x,0 ≤ m x
  dominates : ∀ᵐ x ∂dV g,‖sectionOf g h u x‖ ^ 2 ≤ m x
  error : Continuous w
  charge : ∀ v : Tests P p q,∀ x,0 ≤ errorCharge g h w v x
  bound : ∀ v : Tests P p q,∀ᵐ x ∂dV g,‖⟪sectionOf g h u x,atFibre g h p q x v⟫_ℂ‖ ^ 2 ≤
    ρ x * errorCharge g h w v x

theorem error_integrable {w : X → ℝ} (hw : Continuous w) (v : Tests P p q) :
    Integrable (fun x ↦ w x * ‖atFibre g h p q x v‖ ^ 2) (dV g) := by
  simp only [atFibre_norm_sq]
  obtain ⟨K,hk,hv⟩ := test_compact v
  apply (hw.mul (Complex.continuous_re.comp
    (point_continuous g h v.val v.val))).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro hk (fun x hx ↦ ?_)
  have hz : point g h v.val v.val x = 0 :=
    Carried.value_zero g (Supported.pair h (Or.inr hv)) x hx
  change w x * (point g h v.val v.val x).re = 0
  rw [hz,Complex.zero_re,mul_zero]

variable {ρ m w : X → ℝ} {u : L2Forms g h p (q+1)}

theorem error_estimate (hg : g.Kahler) (hu : CostWithError g h u ρ m w)
    (v : Tests P p (q+1)) :
    ‖⟪u,embed g h p (q+1) v⟫_ℂ‖ ^ 2 ≤
      (∫ x,ρ x ∂dV g) * (‖embed g h p (q+2) (testD P p (q+1) v)‖ ^ 2 +
        ‖embed g h p q (testB g h p q v)‖ ^ 2 + defect g h w (embed g h p (q+1) v)) := by
  obtain ⟨hi,he⟩ := Represents.pair g h (sectionOf_rep g h u) (represents_test g h v)
  rw [← he]
  have hd := error_integrable g h hu.error v
  have hm : Integrable (errorCharge g h w v) (dV g) := (charge_integrable g h v).add hd
  refine (weighted_cauchy hi hu.cost hm hu.nonneg (hu.charge v) (hu.bound v)).trans
    (mul_le_mul_of_nonneg_left ?_ (integral_nonneg hu.nonneg))
  unfold errorCharge
  rw [integral_add (charge_integrable g h v) hd,defect_test]
  exact add_le_add_left (charge_energy g h hg v) _

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
