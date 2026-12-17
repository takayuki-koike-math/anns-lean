module

public import ANNS.ChapterIII.LineCurvature

/-! # ANNS III.2.21. Rank-one curvature patches to a scalar form independently of the frame -/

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

open Bidegree.WithFrame.Connection

namespace Metric

open scoped ComplexOrder ComplexConjugate

variable {L : Presentation A V 1} (h h' : L.Metric) (a b c : L.Display)

theorem lineTheta_change (e : a.base ≤ b.base) :
    h.lineTheta a = pull (a.substitution b e) (h.lineTheta b) := by
  have ht := congrArg (fun N ↦ N 0 0) (h.theta_change a b (U := ⊤) le_top le_top e)
  have hu := congrArg (fun N ↦ N 0 0) (a.left_transition b e)
  simp only [Matrix.mul_apply,Fin.sum_univ_one,Matrix.one_apply_eq] at ht hu
  change _ = pullM (a.substitution b e) 1 ((h.Θ ⊤).val ⟨b,le_top⟩) 0 0
  rw [ht,mul_assoc]
  have he : ∀ w : Local a.domain, w * a.transitionForm b e 0 0 =
      a.transitionForm b e 0 0 * w := fun w ↦ (scalar_comm (a.transitionMatrix b e 0 0) w).symm
  rw [he,← mul_assoc,hu,one_mul]
  rfl

theorem lineTheta_closed : d (direction a.domain) (h.lineTheta a) = 0 := by
  have hc : Complex.I / (2 * (Real.pi : ℂ)) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  apply (smul_right_injective _ hc)
  dsimp only
  rw [← map_smul (d (direction a.domain)),h.formula_149,exterior_square,smul_zero]

theorem lineTheta_bar : cbar a.domain (h.lineTheta a) = -h.lineTheta a := by
  rw [h.lineTheta_partial,cbar_partial,cbar_partial,localWeight,cbar_scalar,h.phi_real]
  exact eq_neg_of_add_eq_zero_right (mixed_forms _ _)

theorem lineTheta_real :
    cbar a.domain (Complex.I • h.lineTheta a) = Complex.I • h.lineTheta a := by
  rw [cbar_smul,Complex.conj_I,h.lineTheta_bar]
  exact neg_smul_neg Complex.I (h.lineTheta a)

def curvatureForm (U : Opens X) : L.BaseForm U where
  val u := h.lineTheta u.val
  change a b _ _ e := h.lineTheta_change a b e

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
