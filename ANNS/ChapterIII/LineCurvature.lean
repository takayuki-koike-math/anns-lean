module

public import ANNS.ChapterIII.LineWeight
public import ANNS.ChapterIII.ScalarExponential
public import ANNS.ChapterIII.ChernCurvatureTensor

/-! # ANNS III.2.21. Formula (149) with the normalization of III.1.11 -/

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

def localWeight := scalar a.domain (h.φ a)

def lineTheta := (h.Θ ⊤).val ⟨a,le_top⟩ 0 0

theorem lineTheta_eq {W : Opens X} (ha : a.base ≤ W) :
    (h.Θ W).val ⟨a,ha⟩ 0 0 = h.lineTheta a := rfl

theorem formula_149_gamma :
    h.Γ a 0 0 = -onForms a.domain .hol (h.localWeight a) := by
  apply (h.line_unit a).mul_left_cancel
  have t := congrArg (fun M ↦ M 0 0) (chern_equation (h.unit a))
  simp only [opMatrix,Matrix.map_apply,Matrix.mul_apply,Fin.sum_univ_one,includeM_apply] at t
  have he := form_exp (U := a.domain) (f := h.M a 0 0) (g := -h.φ a)
    (fun y hy ↦ h.exponential a ⟨y,hy⟩) .hol
  rw [map_neg,map_neg] at he
  exact t.symm.trans he

theorem lineTheta_type : h.lineTheta a ∈ degree a.domain 1 1 :=
  h.theta_type (U := ⊤) ⟨a,le_top⟩ 0 0

theorem lineTheta_partial :
    h.lineTheta a = onForms a.domain .hol (onForms a.domain .anti (h.localWeight a)) := by
  rw [lineTheta,h.formula_148,opMatrix,Matrix.map_apply,h.formula_149_gamma,map_neg]
  exact (eq_neg_of_add_eq_zero_left (mixed_forms _ _)).symm

theorem formula_149_I :
    Complex.I • h.lineTheta a =
      Complex.I • onForms a.domain .hol (onForms a.domain .anti (h.localWeight a)) :=
  congrArg (Complex.I • ·) (h.lineTheta_partial a)

theorem formula_149 :
    (Complex.I / (2 * (Real.pi : ℂ))) • h.lineTheta a =
      d (direction a.domain) (dc (direction a.domain) (h.localWeight a)) := by
  rw [h.lineTheta_partial,ddc_forms]

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
