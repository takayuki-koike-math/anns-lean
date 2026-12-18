module

public import ANNS.ChapterIII.CuspPullback

/-! # ANNS III.2.64. Transverse line order and the maximal ideal at the cusp -/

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

namespace PlaneCusp

open Oka (HolGerm)
open Oka.HolGerm Oka.Grauert.Coordinate VanishingOrder Atlas
open scoped ENat Weierstrass

def direction : H 2 := ![0,1]
def vertical : HolGerm (H 2) →+* HolGerm ℂ :=
  Oka.Third.baseChange (ray direction) (ray_zero _) (ray_analytic _)

theorem vertical_x : vertical (variableAt 0) = 0 := by
  apply Subtype.ext
  unfold vertical
  rw [pull_coord]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ mul_zero t)

theorem vertical_y : vertical (variableAt 1) = tau := by
  apply Subtype.ext
  unfold vertical
  rw [pull_coord]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ mul_one t)

theorem vertical_value (a : HolGerm (H 2)) :
    value (vertical a) = value a := by
  change value (Oka.germAt (a.representative ∘ ray direction) 0 (analytic_radial _ _)) = _
  rw [Oka.germAt_value,Function.comp_apply,ray_zero]
  exact congrArg Germ.value a.representative_germ

theorem vertical_order (a : HolGerm (H 2)) :
    pointOrder (vertical a) = radial a direction := by
  change pointOrder (Oka.germAt (a.representative ∘ ray direction) 0 (analytic_radial _ _)) = _
  rw [Oka.germAt_zero_center, one_variable]
  rfl

theorem tau_order : pointOrder tau = 1 := by
  rw [tau, one_variable, analyticOrderAt_id]

theorem tau_ne : tau ≠ 0 := by
  intro e
  have t := tau_order
  rw [e,pointOrder,order_zero] at t
  simp at t

theorem vertical_nonunit {a : HolGerm (H 2)} (ha : ¬IsUnit a) :
    1 ≤ pointOrder (vertical a) := by
  rw [Order.one_le_iff_pos,pos_iff_ne_zero,Ne,pointOrder_zero,
    isUnit_iff_value_ne_zero,vertical_value,← isUnit_iff_value_ne_zero]
  exact ha

theorem expand {a : HolGerm (H 2)} (ha : ¬IsUnit a) :
    ∃ c d : HolGerm (H 2), a = c * variableAt 0 + d * variableAt 1 := by
  have ha' : a ∈ Oka.Grauert.Cut.maximal (H 2) := by
    change value a = 0
    exact not_ne_iff.mp (mt (isUnit_iff_value_ne_zero a).mpr ha)
  let e := ContinuousLinearEquiv.refl ℂ (H 2)
  obtain ⟨c,hc⟩ := expansion e ha'
  rw [Fin.sum_univ_two] at hc
  have h (i : Fin 2) : VanishingOrder.coordinate e i = variableAt i := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Eventually.of_forall (coord_eq e i))
  rw [h,h] at hc
  exact ⟨_,_,hc⟩

end PlaneCusp

end ANNS.ChapterIII.ComplexGeometry
