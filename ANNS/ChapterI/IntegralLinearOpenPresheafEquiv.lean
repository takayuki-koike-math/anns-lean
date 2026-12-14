module

public import ANNS.ChapterI.IntegralLinearOpenPresheafCech

/-! # Transport of Cech rows along actual natural section equivalences -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open CategoryTheory Set Function TopologicalSpace

namespace ANNS.Integral.LinearOpenPresheaf
open NativeCechForms

universe u v w
variable {M : Type u} [TopologicalSpace M]
    (P Q : LinearOpenPresheaf.{u,v} M) {ι : Type w} (U : ι → Opens M)

def RowsExact : Prop := ∀ q (c : P.Cochain U (q+1)),
  P.coboundary U (q+1) c=0 → ∃ b,P.coboundary U q b=c

def AugmentationExact : Prop := Injective (P.augmentation U) ∧
  (P.augmentation U).range=(P.coboundary U 0).ker

def augmentationEquiv (h : P.AugmentationExact U) :
    P.obj (ambient U) ≃ₗ[ℤ] (P.coboundary U 0).ker :=
  LinearEquiv.ofBijective ((P.augmentation U).codRestrict _ (P.augmentation_closed U)) (by
    constructor
    · intro a b hab
      exact h.1 (congrArg Subtype.val hab)
    · intro c
      obtain ⟨a,ha⟩ := (show c.val ∈ (P.augmentation U).range from h.2.symm ▸ c.property)
      exact ⟨a,Subtype.ext ha⟩)

structure Iso where
  component : ∀ W,P.obj W ≃ₗ[ℤ] Q.obj W
  natural : ∀ V W h x,component V (P.restriction V W h x)=Q.restriction V W h (component W x)

namespace Iso
variable {P Q} (e : Iso P Q)

def toHom : Hom P Q := ⟨fun W ↦ (e.component W).toLinearMap,e.natural⟩

def cochainEquiv (q : ℕ) : P.Cochain U q ≃ₗ[ℤ] Q.Cochain U q :=
  LinearEquiv.piCongrRight (fun t ↦ e.component (intersection U t))

theorem cochainEquiv_apply (q : ℕ) (c : P.Cochain U q) (t : Fin (q+1) → ι) :
    e.cochainEquiv U q c t=e.component (intersection U t) (c t) := rfl

theorem cochainEquiv_coboundary (q : ℕ) (c : P.Cochain U q) :
    e.cochainEquiv U (q+1) (P.coboundary U q c)=Q.coboundary U q (e.cochainEquiv U q c) :=
  e.toHom.cochainMap_coboundary U q c

theorem cochainEquiv_augmentation (a : P.obj (ambient U)) :
    e.cochainEquiv U 0 (P.augmentation U a)=Q.augmentation U (e.component (ambient U) a) :=
  e.toHom.cochainMap_augmentation U a

include e in
theorem rowsExact (h : Q.RowsExact U) : P.RowsExact U := by
  intro q c hc
  have he : Q.coboundary U (q+1) (e.cochainEquiv U (q+1) c)=0 := by
    rw [← e.cochainEquiv_coboundary,hc,map_zero]
  obtain ⟨b,hb⟩ := h q _ he
  refine ⟨(e.cochainEquiv U q).symm b,?_⟩
  apply (e.cochainEquiv U (q+1)).injective
  rw [e.cochainEquiv_coboundary,LinearEquiv.apply_symm_apply,hb]

include e in
theorem augmentationExact (h : Q.AugmentationExact U) : P.AugmentationExact U := by
  constructor
  · intro a b hab
    apply (e.component (ambient U)).injective
    apply h.1
    rw [← e.cochainEquiv_augmentation,← e.cochainEquiv_augmentation,hab]
  · ext c
    constructor
    · rintro ⟨a,rfl⟩
      exact P.augmentation_closed U a
    · intro hc
      have he : Q.coboundary U 0 (e.cochainEquiv U 0 c)=0 := by
        rw [← e.cochainEquiv_coboundary,show P.coboundary U 0 c=0 from hc,map_zero]
      obtain ⟨a,ha⟩ := (show e.cochainEquiv U 0 c ∈ (Q.augmentation U).range from h.2.symm ▸ he)
      refine ⟨(e.component (ambient U)).symm a,?_⟩
      apply (e.cochainEquiv U 0).injective
      rw [e.cochainEquiv_augmentation,LinearEquiv.apply_symm_apply,ha]

end Iso

theorem rowsExact_of_subsingleton [∀ W,Subsingleton (P.obj W)] : P.RowsExact U := by
  intro q c _
  exact ⟨0,Subsingleton.elim _ _⟩

theorem augmentationExact_of_subsingleton [∀ W,Subsingleton (P.obj W)] : P.AugmentationExact U := by
  constructor
  · intro a b _
    exact Subsingleton.elim _ _
  · ext c
    constructor
    · rintro ⟨a,rfl⟩
      exact P.augmentation_closed U a
    · intro _
      exact ⟨0,Subsingleton.elim _ _⟩

end ANNS.Integral.LinearOpenPresheaf
