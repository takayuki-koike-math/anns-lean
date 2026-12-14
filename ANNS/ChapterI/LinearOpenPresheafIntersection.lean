module

public import ANNS.ChapterI.LinearOpenPresheafEquiv

/-! # Exact Čech rows after intersecting all opens with a fixed open -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
open CategoryTheory Set Function TopologicalSpace

namespace ANNS.LinearOpenPresheaf
open NativeCechForms

universe u v w
variable {M : Type u} [TopologicalSpace M]
    (P : LinearOpenPresheaf.{u,v} M) (B : Opens M) {ι : Type w} (U : ι → Opens M)

def intersect : LinearOpenPresheaf M where
  obj W := P.obj (W ⊓ B)
  restriction W V h := P.restriction (W ⊓ B) (V ⊓ B) (inf_le_inf h le_rfl)
  restriction_refl W x := P.restriction_refl (W ⊓ B) x
  restriction_comp _ _ _ _ _ x := P.restriction_comp _ _ _ _ _ x

def intoIntersection : Hom P (P.intersect B) where
  component W := P.restriction (W ⊓ B) W inf_le_left
  natural _ _ h x := (P.restriction_comp _ _ _ inf_le_left h x).trans
    (P.restriction_comp _ _ _ (inf_le_inf h le_rfl) inf_le_left x).symm

def Hom.intersect {P Q : LinearOpenPresheaf.{u,v} M} (f : Hom P Q) (B : Opens M) :
    Hom (P.intersect B) (Q.intersect B) where
  component W := f.component (W ⊓ B)
  natural _ _ h x := f.natural _ _ (inf_le_inf h le_rfl) x

def restrictEqual {V W : Opens M} (h : V=W) : P.obj V ≃ₗ[ℂ] P.obj W where
  toLinearMap := P.restriction W V h.ge
  invFun := P.restriction V W h.le
  left_inv x := (P.restriction_comp _ _ _ _ _ x).trans (P.restriction_refl _ _)
  right_inv x := (P.restriction_comp _ _ _ _ _ x).trans (P.restriction_refl _ _)

theorem intersect_ambient : ambient U ⊓ B=ambient (fun i ↦ U i ⊓ B) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx.1
    exact Opens.mem_iSup.mpr ⟨i,hi,hx.2⟩
  · intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨Opens.mem_iSup.mpr ⟨i,hi.1⟩,hi.2⟩

theorem intersect_intersection {q : ℕ} (t : Fin (q+1) → ι) :
    intersection U t ⊓ B=intersection (fun i ↦ U i ⊓ B) t :=
  le_antisymm (fun _ h i ↦ ⟨h.1 i,h.2⟩) (fun _ h ↦ ⟨fun i ↦ (h i).1,(h 0).2⟩)

def intersectEquiv (q : ℕ) :
    (P.intersect B).Cochain U q ≃ₗ[ℂ] P.Cochain (fun i ↦ U i ⊓ B) q :=
  LinearEquiv.piCongrRight (fun t ↦ P.restrictEqual (intersect_intersection B U t))

theorem intersectEquiv_coboundary (q : ℕ) (c : (P.intersect B).Cochain U q) :
    P.intersectEquiv B U (q+1) ((P.intersect B).coboundary U q c)=
      P.coboundary (fun i ↦ U i ⊓ B) q (P.intersectEquiv B U q c) := by
  funext t
  change P.restriction _ _ (intersect_intersection B U t).ge
    ((P.intersect B).coboundary U q c t)=_
  rw [coboundary_apply,coboundary_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  congr 1
  exact (P.restriction_comp _ _ _ (intersect_intersection B U t).ge
    (inf_le_inf (intersection_le U i.succAbove t) le_rfl) _).trans
      (P.restriction_comp _ _ _ (intersection_le (fun i ↦ U i ⊓ B) i.succAbove t)
        (intersect_intersection B U (t ∘ i.succAbove)).ge _).symm

theorem intersectEquiv_augmentation (a : (P.intersect B).obj (ambient U)) :
    P.intersectEquiv B U 0 ((P.intersect B).augmentation U a)=
      P.augmentation (fun i ↦ U i ⊓ B) (P.restrictEqual (intersect_ambient B U) a) := by
  funext t
  exact (P.restriction_comp _ _ _ (intersect_intersection B U t).ge
    (inf_le_inf (intersection_le_ambient U t) le_rfl) a).trans
      (P.restriction_comp _ _ _ (intersection_le_ambient (fun i ↦ U i ⊓ B) t)
        (intersect_ambient B U).ge a).symm

theorem intersect_rows (h : P.RowsExact (fun i ↦ U i ⊓ B)) : (P.intersect B).RowsExact U := by
  intro q c hc
  have he : P.coboundary (fun i ↦ U i ⊓ B) (q+1) (P.intersectEquiv B U (q+1) c)=0 := by
    rw [← intersectEquiv_coboundary,hc,map_zero]
  obtain ⟨b,hb⟩ := h q _ he
  refine ⟨(P.intersectEquiv B U q).symm b,?_⟩
  apply (P.intersectEquiv B U (q+1)).injective
  rw [intersectEquiv_coboundary,LinearEquiv.apply_symm_apply,hb]

theorem intersect_aug (h : P.AugmentationExact (fun i ↦ U i ⊓ B)) :
    (P.intersect B).AugmentationExact U := by
  constructor
  · intro a b hab
    apply (P.restrictEqual (intersect_ambient B U)).injective
    apply h.1
    rw [← intersectEquiv_augmentation,← intersectEquiv_augmentation,hab]
  · ext c
    constructor
    · rintro ⟨a,rfl⟩
      exact (P.intersect B).augmentation_closed U a
    · intro hc
      have he : P.coboundary (fun i ↦ U i ⊓ B) 0 (P.intersectEquiv B U 0 c)=0 := by
        rw [← intersectEquiv_coboundary,show (P.intersect B).coboundary U 0 c=0 from hc,map_zero]
      obtain ⟨a,ha⟩ := (show P.intersectEquiv B U 0 c ∈ (P.augmentation (fun i ↦ U i ⊓ B)).range from h.2.symm ▸ he)
      refine ⟨(P.restrictEqual (intersect_ambient B U)).symm a,?_⟩
      apply (P.intersectEquiv B U 0).injective
      rw [intersectEquiv_augmentation,LinearEquiv.apply_symm_apply,ha]

end ANNS.LinearOpenPresheaf
