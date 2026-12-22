module

public import ANNS.ChapterIII.InverseNakano
public import ANNS.ChapterIII.CurvatureLowerBound

/-! # ANNS III.2.109. Passing a scalar coercivity bound on the Nakano endomorphism to its pointwise inverse -/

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
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

set_option backward.defeqAttrib.useBackward true

variable {c : X → ℝ}

theorem bounds_fibre (hb : Bounds g h p q c) (x : X) (v : Fibre g h p q x) :
    c x * ‖v‖ ^ 2 ≤ (⟪v,atA g h p q x v⟫_ℂ).re := by
  obtain ⟨u,rfl⟩ := atFibre_onto g h p q x v
  rw [← charge_eq,atFibre_norm_sq]
  exact bounds_apply g h hb (test_degree u) x

theorem bounds_inverse (hb : Bounds g h p q c) (hp : PositiveA g h p q)
    (x : X) (hc : 0 < c x) (v : Fibre g h p q x) :
    (⟪inverseA g h hp x v,v⟫_ℂ).re ≤ ‖v‖ ^ 2 / c x := by
  let y := inverseA g h hp x v
  have ha := bounds_fibre g h hb x y
  rw [show atA g h p q x y = v from inverseA_right g h hp x v] at ha
  have he := (Complex.re_le_norm ⟪y,v⟫_ℂ).trans (norm_inner_le_norm y v)
  refine he.trans ((le_div_iff₀ hc).mpr ?_)
  have hn : c x * ‖y‖ ≤ ‖v‖ := by
    by_cases hy : y = 0
    · simp [hy]
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hy)
    rw [mul_assoc,← sq,mul_comm ‖v‖]
    exact ha.trans he
  rw [mul_comm _ (c x),← mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
