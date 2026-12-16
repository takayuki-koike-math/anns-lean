module

public import ANNS.ChapterII.GeometricDescentMatrixSections

/-! # ANNS II.3.103. Pointwise invertibility suffices for regular matrix sections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

theorem unit_of_nowhere_zero (a : B.ring U) (h : ∀ x : U, a.val x ≠ 0) : IsUnit a := by
  have he : B.represents.sheafify.pred (fun x : U ↦ (a.val x)⁻¹) := by
    intro x
    obtain ⟨V,hv,i,f,hf⟩ := a.property x
    refine ⟨V,hv,i,fun y ↦ (f y)⁻¹,fun y ↦ ?_⟩
    have e : f y.val = a.val (i y) := (hf y).2
    exact ⟨B.inv (hf y).1 (e.symm ▸ h (i y)),congrArg Inv.inv e⟩
  refine ⟨⟨a,⟨fun x ↦ (a.val x)⁻¹,he⟩,?_,?_⟩,rfl⟩
  · exact Subtype.ext (funext fun x ↦ mul_inv_cancel₀ (h x))
  · exact Subtype.ext (funext fun x ↦ inv_mul_cancel₀ (h x))

theorem unit_of_pointwise (m : Rect (X := space B) r r U)
    (h : ∀ x : U, IsUnit ((atPoint B x).mapMatrix m)) : IsUnit m := by
  rw [Matrix.isUnit_iff_isUnit_det]
  apply unit_of_nowhere_zero (B := B) (U := U)
  intro x
  change atPoint B x m.det ≠ 0
  rw [RingHom.map_det]
  have e := h x
  rw [Matrix.isUnit_iff_isUnit_det] at e
  exact e.ne_zero

theorem unit_entries (f : S → ComplexGL r) (h : entries B U (fun x ↦ (f x).val)) :
    IsUnit (fromEntries B U _ h) := by
  apply unit_of_pointwise
  intro x
  rw [fromEntries_value]
  exact (f x.val).isUnit

def ofEntries (f : S → ComplexGL r) (h : entries B U (fun x ↦ (f x).val)) :
    GLr (X := space B) r U :=
  (unit_entries f h).unit

theorem ofEntries_value (f : S → ComplexGL r) (h : entries B U (fun x ↦ (f x).val)) (x : U) :
    evaluate B x (ofEntries f h) = f x.val :=
  Units.ext (fromEntries_value _ h x)

theorem ofEntries_continuous (f : S → ComplexGL r) (h : entries B U (fun x ↦ (f x).val)) :
    ContinuousOn f U := by
  apply (continuousOn_evaluateOn (ofEntries f h)).congr
  intro x hx
  rw [evaluateOn_mem _ hx]
  exact (ofEntries_value f h ⟨x,hx⟩).symm

end ANNS.ChapterII.Ringed.GeometricDescent
