module

public import ANNS.ChapterII.BundleSheafEquivalence
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # ANNS II.3.108. Simultaneous local representatives and inversion after shrinking. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.BundleSections

open Descent.Frame InternalHom
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S}
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {W : S → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]

variable {P : Regular B V} {Q : Regular B W}
open scoped Classical

variable {I : Type} [Fintype I]

theorem Framed.simultaneous (h : Framed P) (x : S) (hx : x ∈ U) (v : I → V x) :
    ∃ (T : Opens S) (_ : T ≤ U) (ht : x ∈ T) (r : I → sec P.sheaf T),
      ∀ i, P.ev (r i) ⟨x,ht⟩ = v i := by
  choose D hd r hr using fun i ↦ h.enough x (v i)
  have hc : x ∈ iInf D := by
    change x ∈ ((iInf D : Opens S) : Set S)
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr hd
  let l (i : I) : U ⊓ iInf D ≤ D i := inf_le_right.trans (iInf_le D i)
  exact ⟨_,inf_le_left,⟨hx,hc⟩,fun i ↦ resM (l i) (r i),hr⟩

theorem isUnit_near (x : U) (a : B.ring U) (ha : a.val x ≠ 0) :
    ∃ (D : Opens S) (h : D ≤ U), x.val ∈ D ∧ IsUnit (B.restrict (homOfLE h) a) := by
  obtain ⟨D,i,hx,h⟩ := (space B).isUnit_res_of_isUnit_germ U a x.val x.property
    (B.unit_germ x.property a ha)
  exact ⟨D,i.le,hx,h⟩

theorem matrix_near (x : U) (m : Matrix I I (B.ring U))
    (hm : (value B x).mapMatrix m = 1) :
    ∃ (D : Opens S) (h : D ≤ U), x.val ∈ D ∧
      Function.Surjective ((B.restrict (homOfLE h)).mapMatrix m).mulVec := by
  have hd : value B x m.det ≠ 0 := by rw [RingHom.map_det,hm,Matrix.det_one]; exact one_ne_zero
  obtain ⟨D,h,hx,hu⟩ := isUnit_near x m.det hd
  refine ⟨D,h,hx,Matrix.mulVec_surjective_iff_isUnit.mpr ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det,← RingHom.map_det]
  exact hu

end ANNS.ChapterII.Ringed.BundleSections
