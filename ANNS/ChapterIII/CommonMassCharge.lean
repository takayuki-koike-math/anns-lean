module

public import ANNS.ChapterIII.PointwiseErrorCharge
public import ANNS.ChapterIII.SectionsUnderChange

/-! # ANNS III.2.113. A common majorant gives uniform cost on every larger base metric -/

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

variable (G : Fundamental.Metric b) {ε δ m : X → ℝ}

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem degreeFactor_pos (q : ℕ) (hε : ∀ x,0 < ε x) (x : X) :
    0 < degreeFactor (q+1) ε x := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos q)) (hε x)

theorem cost_with_majorant (he : Dominates G g) (hε : ∀ x,0 < ε x)
    (hc : Continuous δ) (hd : ∀ x,0 ≤ δ x) (hl : SmoothCurvatureLower g h (ε - δ))
    (hm : Integrable m (dV g)) (hn : ∀ x,0 ≤ m x)
    (hi : Integrable (fun x ↦ m x / degreeFactor (q+1) ε x) (dV g))
    {u : L2Forms g h n (q+1)} (hu : ∀ᵐ x ∂dV g,‖sectionOf g h u x‖ ^ 2 ≤ m x) :
    CostWithError G h (changeL2 g h G he (q+1) u)
      (fun x ↦ m x / degreeFactor (q+1) ε x / ratio g G x)
      (fun x ↦ m x / ratio g G x) (degreeFactor (q+1) δ) := by
  refine ⟨integrable_div g G hi,fun x ↦ div_nonneg
    (div_nonneg (hn x) (degreeFactor_pos q hε x).le) (ratio_pos g G x).le,
    integrable_div g G hm,fun x ↦ div_nonneg (hn x) (ratio_pos g G x).le,
    ?_,continuous_const.mul hc,point_charge_nonneg g h G he hε hd hl,?_⟩
  · filter_upwards [section_change g h G he u,(volume_ac g G).ae_le hu] with x hx hm'
    rw [hx,le_div_iff₀ (ratio_pos g G x),mul_comm]
    exact (formula_185 g h G he x (sectionOf g h u x)).trans hm'
  intro v
  filter_upwards [section_change g h G he u,(volume_ac g G).ae_le hu] with x hx hm'
  rw [hx]
  refine (point_charge_bound g h G he hε hd hl v x _).trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hm' (degreeFactor_pos q hε x).le) (ratio_pos g G x).le)
    (point_charge_nonneg g h G he hε hd hl v x)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
