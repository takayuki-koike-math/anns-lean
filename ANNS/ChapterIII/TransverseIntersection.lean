module

public import ANNS.ChapterIII.ParametrizedProduct

/-! # ANNS III.2.101. Integration currents of the two axes, arbitrary potentials, commutativity and total mass -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open ANNS.ChapterIII.Jacobian

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {W : Opens (H p)} {F : H p → H n}

namespace Axes

open PotentialCurrent Poles Hypersurface
open scoped Laplacian
variable {i j : Fin 2}

open OneOne Plurisubharmonic.Representation

/-- Index by the coordinate that vanishes. -/
def divisorCurrent (i : Fin 2) := Lelong.ddc (distribution i)

theorem axis_potential (i : Fin 2) :
    HasPotential (divisorCurrent i) (Plurisubharmonic.scale factor ∘ logCoord i) :=
  ⟨(potential i).scaled factor_pos,ddc_potential (potential i)⟩

theorem pulls (j : Fin 2) :
    Pull (embed j) (divisorCurrent j)
      (current line (Plurisubharmonic.scale factor ∘ (logCoord j ∘ embed j))) :=
  ⟨(param j).sub.analytic,(param j).sub.map,_,axis_potential j,(pull_potential j).scaled factor_pos,rfl⟩

theorem isProduct (he : i ≠ j) :
    (param i).IsProduct (divisorCurrent i) (divisorCurrent j) (product i) := by
  constructor
  · intro η
    rw [divisorCurrent,lelong_poincare he.symm,coefficients_action,axis,ProperParam.integration_action]
  refine ⟨_,pulls i,?_⟩
  intro η
  rw [product_eq,map_smul,LinearMap.smul_apply,dd_apply (weighted_axis_type i),
    weightedAxis,ProperParam.integration_action,(param i).restriction_action (pull_potential i),
    current_scaled (pull_potential i) factor_pos,map_smul,LinearMap.smul_apply,smul_eq_mul,
    smul_eq_mul,scale,factor,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat,
    mul_left_comm]

theorem product_iff (he : i ≠ j) (S : Field (Current plane) 2) :
    (param i).IsProduct (divisorCurrent i) (divisorCurrent j) S ↔ S = point := by
  have hp := isProduct he
  rw [intersection] at hp
  exact ⟨fun h ↦ h.unique hp,fun e ↦ e.symm ▸ hp⟩

theorem example_2_101 :
    (param 0).IsProduct (divisorCurrent 0) (divisorCurrent 1) point ∧
    (param 1).IsProduct (divisorCurrent 1) (divisorCurrent 0) point ∧
    (∀ φ : Test plane,action plane point (φ ⊗ₜ[ℂ] 1) = φ 0) ∧
    component (M := Current plane) (density 2) point = atOrigin ∧
    pointMass.support = {0} ∧ IsCompact pointMass.support ∧ pointMass univ = 1 := by
  refine ⟨(product_iff zero_ne_one _).mpr rfl,(product_iff one_ne_zero _).mpr rfl,
    fun φ ↦ ?_,?_,support,compact,mass⟩
  · rw [← intersection 0,action_product]
  rw [← intersection 0,coefficient_product]

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
