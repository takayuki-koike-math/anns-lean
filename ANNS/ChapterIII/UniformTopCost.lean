module

public import ANNS.ChapterIII.SectionsUnderChange
public import ANNS.ChapterIII.CompleteTopDegree

/-! # ANNS III.2.111. The original gamma-integral controls the sharper cost for every larger metric -/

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

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open GraphCore L2Existence
open scoped LinearPMap

variable (g' : Fundamental.Metric b) {u : L2Forms g h n (q+1)}

theorem inverseWeight_change (hp : h.IsPositive) (he : Dominates g' g) :
    ∀ᵐ x ∂dV g', inverseWeight g' h (positive_top_succ g' h q hp)
      (changeL2 g h g' he (q+1) u) x ≤
      inverseWeight g h (positive_top_succ g h q hp) u x / ratio g g' x := by
  filter_upwards [section_change g h g' he u] with x hx
  rw [le_div_iff₀ (ratio_pos g g' x),mul_comm,inverseWeight,hx]
  exact formula_186 g h g' hp he x (sectionOf g h u x)

theorem gamma_cost_nonneg (hp : h.IsPositive) (e : q+1 ≤ n) (x : X) :
    0 ≤ weight g h (gammaSum g h e) u x :=
  div_nonneg (sq_nonneg _) (gammaSum_positive g h ((positive_iff_displays h).mp hp)
    e (Nat.succ_pos _) x).le

/-- A measurable majorant in the original metric is enough. No regularity
of a frame of eigenvectors or choice of local L² representatives enters. -/
theorem uniform_cost (hp : h.IsPositive) (he : Dominates g' g) (e : q+1 ≤ n)
    (hi : Integrable (weight g h (gammaSum g h e) u) (dV g)) :
    Cost g' h (changeL2 g h g' he (q+1) u)
      (fun x ↦ weight g h (gammaSum g h e) u x / ratio g g' x) := by
  have ha := positive_top_succ g' h q hp
  refine ⟨fun x ↦ div_nonneg (gamma_cost_nonneg g h hp e x) (ratio_pos g g' x).le,
    HodgeVolume.integrable_div g g' hi,?_,?_⟩
  · intro a x
    rw [charge_eq]
    exact (positive_point g' h ha x).nonneg.re_inner_nonneg_right _
  intro a
  filter_upwards [inverseWeight_change g h g' (u := u) hp he] with x hx
  rw [charge_eq]
  have hz := positive_point g' h ha x
  refine (hz.cauchy _ _).trans (mul_le_mul_of_nonneg_right ?_
    (hz.nonneg.re_inner_nonneg_right _))
  exact hx.trans (div_le_div_of_nonneg_right (inverseWeight_le g h e (Nat.succ_pos _) hp u x)
    (ratio_pos g g' x).le)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
