module

public import ANNS.ChapterII.HomGermRelations

/-! # ANNS II.3.103 and II.3.108. Actual inverses on neighborhoods and openness of the isomorphism locus. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.HomGerm

open Modules Descent Descent.Frame Twist.LocalCoordinates TensorStalk
open InternalHom (homSheaf atOpen compose ofHom)
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V D T : Opens X} {M N P : Modules.Mod X} {x : X}


theorem inverse_near (hm : FiniteLocallyFree M) (hn : FiniteLocallyFree N)
    (a : sec (homSheaf M N) U) (hx : x ∈ U) (he : Function.Bijective (value a hx)) :
    ∃ (D : Opens X) (k : D ≤ U) (_ : x ∈ D) (b : sec (homSheaf N M) D),
      ∀ (y : X) (hy : y ∈ D), Function.LeftInverse (value b hy) (value a (k hy)) ∧
        Function.RightInverse (value b hy) (value a (k hy)) := by
  let e := LinearEquiv.ofBijective (value a hx) he
  obtain ⟨V,k,hv,b,hb⟩ := represent hn hx e.symm.toLinearMap
  have hl : Function.LeftInverse (value b hv) (value (resM k a) hv) := by
    rw [hb,value_res]
    exact e.left_inv
  have hr : Function.LeftInverse (value (resM k a) hv) (value b hv) := by
    rw [hb,value_res]
    exact e.right_inv
  obtain ⟨D,l,hd,h₁⟩ := identity_near hm _ _ hv hl
  obtain ⟨T,m,ht,h₂⟩ := identity_near hn _ _ hv hr
  let n : D ⊓ T ≤ V := inf_le_left.trans l
  refine ⟨D ⊓ T,n.trans k,⟨hd,ht⟩,resM n b,fun y hy ↦ ?_⟩
  have h := h₁ y hy.1
  have j := h₂ y hy.2
  rw [value_res] at h j ⊢
  exact ⟨h,j⟩

theorem bijective_near (hm : FiniteLocallyFree M) (hn : FiniteLocallyFree N)
    (a : sec (homSheaf M N) U) (hx : x ∈ U) (he : Function.Bijective (value a hx)) :
    ∃ (D : Opens X) (k : D ≤ U), x ∈ D ∧ ∀ (y : X) (hy : y ∈ D),
      Function.Bijective (value a (k hy)) := by
  obtain ⟨D,k,hd,_,hb⟩ := inverse_near hm hn a hx he
  exact ⟨D,k,hd,fun y hy ↦ ⟨(hb y hy).1.injective,(hb y hy).2.surjective⟩⟩

theorem isOpen_bijective (hm : FiniteLocallyFree M) (hn : FiniteLocallyFree N) (a : M ⟶ N) :
    IsOpen {y : X | Function.Bijective (pointMap y a)} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x h
  have hx : x ∈ (⊤ : Opens X) := trivial
  obtain ⟨D,k,hd,ha⟩ := bijective_near hm hn (ofHom a ⊤) hx (by rw [global]; exact h)
  exact ⟨D,fun y hy ↦ by have := ha y hy; rw [global] at this; exact this,D.isOpen,hd⟩

end ANNS.ChapterII.Ringed.HomGerm
