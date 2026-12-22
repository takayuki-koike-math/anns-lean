module

public import ANNS.ChapterIII.UedaGaugeSeparation
public import ANNS.ChapterIII.UedaReverse
public import ANNS.ChapterIII.UedaDiameter

/-! # ANNS III.2.204. A translation-invariant metric on unitary classes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Cech

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I J G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {U : I → Opens X} {V : J → Opens X}
attribute [local instance] realModule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {φ : Class X ℝ →ₗ[ℝ] E} {D : ℝ}

theorem quotient_add (hD : Larger φ D) (x y : Class X Torus) :
    quotientLength φ D (x + y) ≤ quotientLength φ D x + quotientLength φ D y := by
  by_cases hx : x ∈ Set.range (onClass X turn)
  · by_cases hy : y ∈ Set.range (onClass X turn)
    · have ax : (lengths φ x).Nonempty := by
        obtain ⟨u,h⟩ := hx
        exact ⟨_,u,h,rfl⟩
      have ay : (lengths φ y).Nonempty := by
        obtain ⟨v,h⟩ := hy
        exact ⟨_,v,h,rfl⟩
      apply sub_le_iff_le_add.mp
      rw [show quotientLength φ D x = sInf (lengths φ x) by rw [quotientLength,ite_eq_left hx]]
      refine le_csInf ax ?_
      rintro _ ⟨u,hu,rfl⟩
      apply sub_le_iff_le_add.mpr
      apply sub_le_iff_le_add'.mp
      rw [show quotientLength φ D y = sInf (lengths φ y) by rw [quotientLength,ite_eq_left hy]]
      refine le_csInf ay ?_
      rintro _ ⟨v,hv,rfl⟩
      apply sub_le_iff_le_add'.mpr
      rw [← hu,← hv,← map_add]
      exact (quotient_le φ D _).trans (by rw [map_add]; exact norm_add_le _ _)
    rw [quotient_outside _ _ hy]
    exact (hD.bound _).trans (le_add_of_nonneg_left (quotient_nonneg hD _))
  rw [quotient_outside _ _ hx]
  exact (hD.bound _).trans (le_add_of_nonneg_right (quotient_nonneg hD _))

theorem quotient_triangle (hD : Larger φ D) (x y z : Class X Torus) :
    quotientDistance φ D x z ≤ quotientDistance φ D x y + quotientDistance φ D y z := by
  unfold quotientDistance
  rw [show z - x = (y - x) + (z - y) by abel]
  exact quotient_add hD _ _

variable [CompactSpace X] [T2Space X] (A : ComplexGeometry.Atlas X)

include A in
theorem quotient_zero_iff (e : Class X ℝ ≃ₗ[ℝ] E) (hD : Larger e.toLinearMap D)
    (z : Class X Torus) : quotientLength e.toLinearMap D z = 0 ↔ z = 0 := by
  refine ⟨fun h => ?_,fun h => by rw [h,quotient_zero]⟩
  obtain ⟨J,f,V,hv,c,r⟩ := class_cover A
  obtain ⟨a,ha,rfl⟩ := r Torus z
  obtain ⟨K,_,k⟩ := reverse_distance c r e hD
  have t := k _ ha
  rw [h,mul_zero] at t
  exact class_zero_of_distance hv ha (t.antisymm (distance_nonneg (unitary _)))

include A in
theorem distance_eq_zero_iff (e : Class X ℝ ≃ₗ[ℝ] E) (hD : Larger e.toLinearMap D)
    (x y : Class X Torus) : quotientDistance e.toLinearMap D x y = 0 ↔ x = y := by
  rw [quotientDistance,quotient_zero_iff A e hD,sub_eq_zero,eq_comm]

/-- This structure is installed locally, leaving the Picard group untouched. -/
@[instance_reducible] def unitaryMetric (A : ComplexGeometry.Atlas X)
    (e : Class X ℝ ≃ₗ[ℝ] E) (hD : Larger e.toLinearMap D) : MetricSpace (Class X Torus) where
  dist := quotientDistance e.toLinearMap D
  dist_self x := by change quotientLength _ _ (x - x) = 0; rw [sub_self,quotient_zero]
  dist_comm := distance_comm _ _
  dist_triangle := quotient_triangle hD
  eq_of_dist_eq_zero {x y} := (distance_eq_zero_iff A e hD x y).mp

end ANNS.ChapterIII.UedaEstimate.Cech
