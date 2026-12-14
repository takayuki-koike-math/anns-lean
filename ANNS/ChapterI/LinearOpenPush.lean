module

public import ANNS.ChapterI.LinearOpenPresheafIntersection

/-! # I.8.42. Direct images preserve exact Čech rows and augmentation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
open CategoryTheory Set Function TopologicalSpace

namespace ANNS.LinearOpenPresheaf
open NativeCechForms

universe u v w u'
variable {M : Type u} [TopologicalSpace M] {N : Type u'} [TopologicalSpace N]
    (P : LinearOpenPresheaf.{u',v} N) (φ : C(N,M)) {ι : Type w} (U : ι → Opens M)

def pre (W : Opens M) : Opens N := ⟨φ ⁻¹' W,W.isOpen.preimage φ.continuous⟩

theorem pre_mono {W V : Opens M} (h : W ≤ V) : pre φ W ≤ pre φ V := fun _ hx ↦ h hx

def push : LinearOpenPresheaf M where
  obj W := P.obj (pre φ W)
  restriction _ _ h := P.restriction _ _ (pre_mono φ h)
  restriction_refl _ x := P.restriction_refl _ x
  restriction_comp _ _ _ _ _ x := P.restriction_comp _ _ _ _ _ x

def Hom.push {P Q : LinearOpenPresheaf.{u',v} N} (f : Hom P Q) (φ : C(N,M)) :
    Hom (P.push φ) (Q.push φ) where
  component W := f.component (pre φ W)
  natural _ _ h x := f.natural _ _ (pre_mono φ h) x

theorem push_ambient : pre φ (ambient U)=ambient (fun i ↦ pre φ (U i)) := by
  ext z
  change φ z ∈ iSup U ↔ z ∈ iSup (fun i ↦ pre φ (U i))
  rw [Opens.mem_iSup,Opens.mem_iSup]
  rfl

theorem push_intersection {q : ℕ} (t : Fin (q+1) → ι) :
    pre φ (intersection U t)=intersection (fun i ↦ pre φ (U i)) t :=
  le_antisymm (fun _ h i ↦ h i) (fun _ h i ↦ h i)

def pushEquiv (q : ℕ) :
    (P.push φ).Cochain U q ≃ₗ[ℂ] P.Cochain (fun i ↦ pre φ (U i)) q :=
  LinearEquiv.piCongrRight (fun t ↦ P.restrictEqual (push_intersection φ U t))

theorem pushEquiv_coboundary (q : ℕ) (c : (P.push φ).Cochain U q) :
    P.pushEquiv φ U (q+1) ((P.push φ).coboundary U q c)=
      P.coboundary (fun i ↦ pre φ (U i)) q (P.pushEquiv φ U q c) := by
  funext t
  change P.restriction _ _ (push_intersection φ U t).ge
    ((P.push φ).coboundary U q c t)=_
  rw [coboundary_apply,coboundary_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  congr 1
  exact (P.restriction_comp _ _ _ (push_intersection φ U t).ge
    (pre_mono φ (intersection_le U i.succAbove t)) _).trans
      (P.restriction_comp _ _ _ (intersection_le (fun i ↦ pre φ (U i)) i.succAbove t)
        (push_intersection φ U (t ∘ i.succAbove)).ge _).symm

theorem pushEquiv_augmentation (a : (P.push φ).obj (ambient U)) :
    P.pushEquiv φ U 0 ((P.push φ).augmentation U a)=
      P.augmentation (fun i ↦ pre φ (U i)) (P.restrictEqual (push_ambient φ U) a) := by
  funext t
  exact (P.restriction_comp _ _ _ (push_intersection φ U t).ge
    (pre_mono φ (intersection_le_ambient U t)) a).trans
      (P.restriction_comp _ _ _ (intersection_le_ambient (fun i ↦ pre φ (U i)) t)
        (push_ambient φ U).ge a).symm

theorem push_rows (h : P.RowsExact (fun i ↦ pre φ (U i))) : (P.push φ).RowsExact U := by
  intro q c hc
  have he : P.coboundary (fun i ↦ pre φ (U i)) (q+1) (P.pushEquiv φ U (q+1) c)=0 := by
    rw [← pushEquiv_coboundary,hc,map_zero]
  obtain ⟨b,hb⟩ := h q _ he
  refine ⟨(P.pushEquiv φ U q).symm b,?_⟩
  apply (P.pushEquiv φ U (q+1)).injective
  rw [pushEquiv_coboundary,LinearEquiv.apply_symm_apply,hb]

theorem push_aug (h : P.AugmentationExact (fun i ↦ pre φ (U i))) :
    (P.push φ).AugmentationExact U := by
  constructor
  · intro a b hab
    apply (P.restrictEqual (push_ambient φ U)).injective
    apply h.1
    rw [← pushEquiv_augmentation,← pushEquiv_augmentation,hab]
  · ext c
    constructor
    · rintro ⟨a,rfl⟩
      exact (P.push φ).augmentation_closed U a
    · intro hc
      have he : P.coboundary (fun i ↦ pre φ (U i)) 0 (P.pushEquiv φ U 0 c)=0 := by
        rw [← pushEquiv_coboundary,show (P.push φ).coboundary U 0 c=0 from hc,map_zero]
      obtain ⟨a,ha⟩ := (show P.pushEquiv φ U 0 c ∈ (P.augmentation (fun i ↦ pre φ (U i))).range from h.2.symm ▸ he)
      refine ⟨(P.restrictEqual (push_ambient φ U)).symm a,?_⟩
      apply (P.pushEquiv φ U 0).injective
      rw [pushEquiv_augmentation,LinearEquiv.apply_symm_apply,ha]

end ANNS.LinearOpenPresheaf
