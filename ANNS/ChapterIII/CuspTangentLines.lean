module

public import ANNS.ChapterIII.CuspTriplePoint

/-! # ANNS III.2.73. Differentials and tangent lines in both intermediate charts. -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace Cusp

open PlaneCusp Panel Principal Cartier Cartier.Pullback LocalEquation Fractions Twist
open ANNS.ChapterIII.VanishingOrder
open scoped ENat

attribute [local instance] Center.separated Center.countable

abbrev coord (i : Fin 2) (z : H 2) := z i
abbrev line (f : H 2 → ℂ) := {v : H 2 | fderiv ℂ f 0 v = 0}

theorem coord_diff (i : Fin 2) (p v : H 2) : fderiv ℂ (coord i) p v = v i := by
  unfold coord
  rw [(hasFDerivAt_apply (𝕜 := ℂ) i p).fderiv]
  rfl

theorem graph_diff (p v : H 2) :
    fderiv ℂ (coord 1 ^ 2 - coord 0) p v = 2 * p 1 * v 1 - v 0 := by
  have h (i : Fin 2) : DifferentiableAt ℂ (coord i) p := differentiableAt_apply i p
  rw [fderiv_sub ((h 1).pow 2) (h 0),fderiv_pow 2 (h 1),sub_apply,
    smul_apply,coord_diff,coord_diff,smul_eq_mul]
  norm_num [coord]

theorem tangent_line :
    line (coord 1 ^ 2 - coord 0) = line (coord 0) := by
  ext v
  change fderiv ℂ _ _ _ = 0 ↔ fderiv ℂ _ _ _ = 0
  rw [graph_diff,coord_diff,Pi.zero_apply,mul_zero,zero_mul,zero_sub,neg_eq_zero]

theorem diagonal_diff (p v : H 2) :
    fderiv ℂ (coord 1 - coord 0) p v = v 1 - v 0 := by
  have h (i : Fin 2) : DifferentiableAt ℂ (coord i) p := differentiableAt_apply i p
  rw [fderiv_sub (h 1) (h 0),sub_apply,coord_diff,coord_diff]

theorem three_lines :
    line (coord 0) ≠ line (coord 1) ∧ line (coord 0) ≠ line (coord 1 - coord 0) ∧
    line (coord 1) ≠ line (coord 1 - coord 0) := by
  have a : ![(0 : ℂ),1] ∈ line (coord 0) :=
    (coord_diff 0 0 ![0,1]).trans rfl
  have b : ![(1 : ℂ),0] ∈ line (coord 1) :=
    (coord_diff 1 0 ![1,0]).trans rfl
  refine ⟨fun e ↦ ?_,fun e ↦ ?_,fun e ↦ ?_⟩
  · have t := e ▸ a
    exact one_ne_zero ((coord_diff 1 0 ![0,1]).symm.trans t)
  · have t := (diagonal_diff 0 ![0,1]).symm.trans (show ![(0 : ℂ),1] ∈ line _ from e ▸ a)
    exact one_ne_zero ((sub_zero (1 : ℂ)).symm.trans t)
  have t := (diagonal_diff 0 ![1,0]).symm.trans (show ![(1 : ℂ),0] ∈ line _ from e ▸ b)
  exact zero_ne_one (sub_eq_zero.mp t)

end Cusp

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
