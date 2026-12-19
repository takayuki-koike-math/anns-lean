module

public import ANNS.ChapterIII.CompensatedCharge
public import ANNS.ChapterIII.CostWithError
public import ANNS.ChapterIII.PointInverseEnergy

/-! # ANNS III.2.113. Top-degree cost on a larger metric with curvature error -/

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

def SmoothCurvatureLower (c : X → ℝ) : Prop :=
  ∀ x,(centralCurvature h b x - (c x : ℂ) • g.val x).PosSemidef

variable (G : Fundamental.Metric b) {ε δ : X → ℝ}

def degreeFactor (q : ℕ) (δ : X → ℝ) (x : X) : ℝ := q * δ x

theorem errorCharge_eq (δ : X → ℝ) (v : Tests P n q) (x : X) :
    errorCharge G h (degreeFactor q δ) v x =
    chargeError (G.val x) (centralCurvature h b x) (centralWeight h b x) q
      (δ x) (centralValue v.val b x) := by
  rw [errorCharge,charge,point_central,central_nakano,atFibre_norm_sq,point_central]
  rfl

theorem point_charge_nonneg (he : Dominates G g)
    (hε : ∀ x,0 < ε x) (hd : ∀ x,0 ≤ δ x) (hl : SmoothCurvatureLower g h (ε - δ))
    (v : Tests P n (q+1)) (x : X) :
    0 ≤ errorCharge G h (degreeFactor (q+1) δ) v x := by
  rw [errorCharge_eq]
  exact chargeError_nonneg (g.property.1 x) (G.property.1 x) (he x)
    (centralWeight_pos h b x) (hε x) (hd x) (hl x) (degree_center (test_degree v) b x 0)

theorem point_charge_bound (he : Dominates G g)
    (hε : ∀ x,0 < ε x) (hd : ∀ x,0 ≤ δ x) (hl : SmoothCurvatureLower g h (ε - δ))
    (v : Tests P n (q+1)) (x : X) (u : Fibre g h n (q+1) x) :
    ‖⟪changeFibre g h G n (q+1) x u,atFibre G h n (q+1) x v⟫_ℂ‖ ^ 2 ≤
      ‖u‖ ^ 2 / degreeFactor (q+1) ε x / ratio g G x *
        errorCharge G h (degreeFactor (q+1) δ) v x := by
  obtain ⟨u,rfl⟩ := atFibre_onto g h _ _ x u
  rw [changeFibre_apply,atFibre_inner,point_central,atFibre_norm_sq,point_central,errorCharge_eq]
  exact compensated_cauchy (g.property.1 x) (G.property.1 x) (he x)
    (ratio_pos g G x) (ratio_det g G x) (centralWeight_pos h b x) (hε x) (hd x) (hl x)
    (degree_center (test_degree v) b x 0) (centralValue u.val b x)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
