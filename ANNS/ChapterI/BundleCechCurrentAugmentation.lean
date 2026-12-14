module

public import ANNS.ChapterI.BundleCechCurrentRows

/-! # The actual global currents are the kernel of the first Cech map

This includes the empty cover. The inverse is the already constructed
LF-continuous gluing operator, and the augmentation is actual restriction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold Simplicial BigOperators Classical

namespace ANNS.BundleCechCurrents
open BundleOpenCurrent NativeCechForms

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : SmoothBundle.CoordinateCover (E := E) (r := r) B) (U : ι → Opens M)

def augmentation : Current C (ambient U) →ₗ[ℂ] Cochain C U 0 where
  toFun T t := restriction C (intersection U t) (ambient U) (intersection_le_ambient U t) T
  map_add' S T := by funext t; exact map_add _ _ _
  map_smul' z S := by funext t; exact map_smul _ _ _

theorem augmentation_closed (T : Current C (ambient U)) : coboundary C U 0 (augmentation C U T)=0 := by
  funext t
  apply ContinuousLinearMap.ext
  intro f
  rw [coboundary_apply_test]
  change (∑ i : Fin 2,(-1 : ℤ)^i.val • T (C.openInclusion (intersection U t) (ambient U)
    (intersection_le_ambient U t) f))=0
  simp [Fin.sum_univ_two]

def singletonTest (i : ι) : C.OpenTestSpace (U i) →L[ℂ]
    C.OpenTestSpace (intersection U (fun _ : Fin 1 ↦ i)) :=
  C.openInclusion _ _ (fun _ hx _ ↦ hx)

def localFamily (c : Cochain C U 0) (i : ι) : Current C (U i) :=
  (c (fun _ : Fin 1 ↦ i)).comp (singletonTest C U i)

theorem localFamily_compatible (c : Cochain C U 0) (hc : coboundary C U 0 c=0) (i j : ι) :
    restriction C (U i ⊓ U j) (U i) inf_le_left (localFamily C U c i)=
      restriction C (U i ⊓ U j) (U j) inf_le_right (localFamily C U c j) := by
  apply ContinuousLinearMap.ext
  intro f
  let t : Fin 2 → ι := Matrix.vecCons i (fun _ : Fin 1 ↦ j)
  let F : C.OpenTestSpace (intersection U t) :=
    C.openInclusion (U i ⊓ U j) (intersection U t)
      (fun _ hx k ↦ Fin.cases hx.1 (fun _ ↦ hx.2) k) f
  have hz := congrArg (fun a : Cochain C U 1 ↦ a t F) hc
  rw [coboundary_apply_test,Fin.sum_univ_two] at hz
  have ht0 : t ∘ (0 : Fin 2).succAbove=(fun _ : Fin 1 ↦ j) := rfl
  have ht1 : t ∘ (1 : Fin 2).succAbove=(fun _ : Fin 1 ↦ i) := by
    funext k
    have hk : k=0 := Subsingleton.elim _ _
    subst k
    rfl
  have he0 := cochain_eval_congr C U c ht0
    (C.openInclusion _ _ (intersection_le U (0 : Fin 2).succAbove t) F)
    (singletonTest C U j (C.openInclusion (U i ⊓ U j) (U j) inf_le_right f)) rfl
  have he1 := cochain_eval_congr C U c ht1
    (C.openInclusion _ _ (intersection_le U (1 : Fin 2).succAbove t) F)
    (singletonTest C U i (C.openInclusion (U i ⊓ U j) (U i) inf_le_left f)) rfl
  have hh : localFamily C U c j (C.openInclusion (U i ⊓ U j) (U j) inf_le_right f)-
      localFamily C U c i (C.openInclusion (U i ⊓ U j) (U i) inf_le_left f)=0 := by
    simpa only [he0,he1,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul,
      Pi.zero_apply,zero_apply,localFamily,ContinuousLinearMap.comp_apply,sub_eq_add_neg] using hz
  exact (sub_eq_zero.mp hh).symm

variable [T2Space M] (P : ManifoldCoverPartition.Partition (E := E) U)

include P in
theorem augmentation_injective : Injective (augmentation C U) := by
  intro S T h
  apply BundleCoverCurrents.gluing_unique C U P
  intro i
  apply ContinuousLinearMap.ext
  intro f
  exact congrArg (fun c : Cochain C U 0 ↦ c (fun _ : Fin 1 ↦ i) (singletonTest C U i f)) h

def glueClosed (c : Cochain C U 0) : Current C (ambient U) :=
  BundleCoverCurrents.glue C U P (localFamily C U c)

theorem augmentation_glueClosed (c : Cochain C U 0) (hc : coboundary C U 0 c=0) :
    augmentation C U (glueClosed C U P c)=c := by
  funext t
  apply ContinuousLinearMap.ext
  intro f
  let g := C.openInclusion (intersection U t) (U (t 0)) (fun _ hx ↦ hx 0) f
  have hr := congrArg (fun S : Current C (U (t 0)) ↦ S g)
    (BundleCoverCurrents.restriction_glue C U P (localFamily C U c) (localFamily_compatible C U c hc) (t 0))
  have ht : (fun _ : Fin 1 ↦ t 0)=t := by
    funext k
    have hk : k=0 := Subsingleton.elim _ _
    subst k
    rfl
  exact hr.trans (cochain_eval_congr C U c ht (singletonTest C U (t 0) g) f rfl)

include P in
theorem augmentation_range : (augmentation C U).range=(coboundary C U 0).ker := by
  ext c
  constructor
  · rintro ⟨T,rfl⟩
    exact augmentation_closed C U T
  · intro hc
    exact ⟨glueClosed C U P c,augmentation_glueClosed C U P c hc⟩

def augmentationEquiv : Current C (ambient U) ≃ₗ[ℂ] (coboundary C U 0).ker :=
  LinearEquiv.ofBijective ((augmentation C U).codRestrict _ (augmentation_closed C U)) (by
    constructor
    · intro S T h
      exact augmentation_injective C U P (congrArg Subtype.val h)
    · intro c
      exact ⟨glueClosed C U P c.val,Subtype.ext (augmentation_glueClosed C U P c.val c.property)⟩)

end ANNS.BundleCechCurrents
