module

public import ANNS.ChapterI.AlgebraicTestDualGluing
public import ANNS.ChapterI.BundleCechCurrentRows
public import ANNS.ChapterI.LinearOpenPresheafEquiv
public import ANNS.ChapterI.NativeCechForms

/-! # Exact positive Čech rows of the algebraic test dual

This uses the same compact supports, cuts and finite activity sets as the
continuous-current construction. No continuity of the functionals is needed.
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

namespace ANNS.AlgebraicTestCech
open AlgebraicTestDual NativeCechForms

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : SmoothBundle.CoordinateCover (E := E) (r := r) B) (U : ι → Opens M)

abbrev Cochain (q : ℕ) := ∀ t : Fin (q+1) → ι,Current C (intersection U t)

open BundleCechCurrents (consTest cons_omit_succ cons_omit_zero cons_face_le
  cons_tail_le weightedConsTest weightedConsTest_face weightedConsTest_tail)
open BundleCoverSplitting

def presheaf : LinearOpenPresheaf M where
  obj W := ModuleCat.of ℂ (Current C W)
  restriction V W h := restriction C V W h
  restriction_refl V T := by apply LinearMap.ext; intro f; rfl
  restriction_comp V W X hVW hWX T := by apply LinearMap.ext; intro f; rfl

abbrev coboundary (q : ℕ) : Cochain C U q →ₗ[ℂ] Cochain C U (q+1) :=
  (presheaf C).coboundary U q

theorem coboundary_apply_test (q : ℕ) (c : Cochain C U q) (t : Fin (q+2) → ι)
    (f : C.OpenTestSpace (intersection U t)) :
    coboundary C U q c t f=∑ i : Fin (q+2),(-1 : ℤ)^i.val •
      c (t ∘ i.succAbove) (C.openInclusion (intersection U t) (intersection U (t ∘ i.succAbove))
        (intersection_le U i.succAbove t) f) := by
  have he := LinearOpenPresheaf.coboundary_apply (presheaf C) U q c t
  change (coboundary C U q c t : Current C (intersection U t))=
    ∑ i : Fin (q+2),(-1 : ℤ)^i.val •
      restriction C (intersection U t) (intersection U (t ∘ i.succAbove))
        (intersection_le U i.succAbove t) (c (t ∘ i.succAbove)) at he
  rw [he]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply]
  rfl

theorem cochain_eval_congr {q : ℕ} (c : Cochain C U q) {t s : Fin (q+1) → ι}
    (h : t=s) (f : C.OpenTestSpace (intersection U t)) (g : C.OpenTestSpace (intersection U s))
    (hfg : f.val=g.val) : c t f=c s g := by
  subst s
  exact congrArg (c t) (Subtype.ext hfg)

theorem closed_cons_identity (q : ℕ) (c : Cochain C U (q+1))
    (hc : coboundary C U (q+1) c=0) (t : Fin (q+2) → ι) (i : ι)
    (f : C.OpenTestSpace (intersection U (Matrix.vecCons i t))) :
    (∑ j : Fin (q+2),(-1 : ℤ)^j.val • c (Matrix.vecCons i (t ∘ j.succAbove))
      (C.openInclusion _ _ (cons_face_le U i t j) f))=
        c t (C.openInclusion _ _ (cons_tail_le U i t) f) := by
  have hz := congrArg (fun a : Cochain C U (q+2) ↦ a (Matrix.vecCons i t) f) hc
  rw [coboundary_apply_test C U (q+1) c _ f,Fin.sum_univ_succ] at hz
  simp only [Fin.val_zero,pow_zero,one_smul,cons_omit_zero,
    Fin.val_succ,pow_succ,mul_smul,neg_one_smul,smul_neg,Finset.sum_neg_distrib] at hz
  have htail : (∑ j : Fin (q+2),(-1 : ℤ)^j.val •
      c (Matrix.vecCons i t ∘ j.succ.succAbove)
        (C.openInclusion _ _ (intersection_le U j.succ.succAbove (Matrix.vecCons i t)) f))=
      ∑ j : Fin (q+2),(-1 : ℤ)^j.val • c (Matrix.vecCons i (t ∘ j.succAbove))
        (C.openInclusion _ _ (cons_face_le U i t j) f) := by
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (((-1 : ℤ)^j.val) • ·)
      (cochain_eval_congr C U c (cons_omit_succ i t j) _ _ rfl)
  rw [htail] at hz
  exact (sub_eq_zero.mp (by simpa only [sub_eq_add_neg,Pi.zero_apply,LinearMap.zero_apply] using hz)).symm

variable [T2Space M] (P : ManifoldCoverPartition.Partition (E := E) U)

def rowPrimitive (q : ℕ) (c : Cochain C U (q+1)) : Cochain C U q := fun t ↦
  AlgebraicTestDual.weightedSum C U P (intersection U t) (intersection_le_ambient U t)
    (fun i ↦ (c (Matrix.vecCons i t)).comp (consTest C U q i t).toLinearMap)

theorem rowPrimitive_finite (q : ℕ) (c : Cochain C U (q+1)) (t : Fin (q+1) → ι)
    (K : Compacts M) (hK : (K : Set M) ⊆ intersection U t)
    (f : C.OpenTestSpace (intersection U t)) (hf : f.val ∈ C.supported K) :
    rowPrimitive C U P q c t f=
      ∑ i ∈ P.active K (hK.trans (intersection_le_ambient U t)),
        c (Matrix.vecCons i t) (consTest C U q i t
          (BundleCoverSplitting.cut C U P (intersection U t) (intersection_le_ambient U t) i f)) :=
  AlgebraicTestDual.weightedSum_finite C U P (intersection U t) (intersection_le_ambient U t) _ K hK f hf

theorem coboundary_rowPrimitive (q : ℕ) (c : Cochain C U (q+1))
    (hc : coboundary C U (q+1) c=0) : coboundary C U q (rowPrimitive C U P q c)=c := by
  funext t
  apply LinearMap.ext
  intro f
  obtain ⟨K,hK,hf⟩ := f.property
  have hface (j : Fin (q+2)) :
      rowPrimitive C U P q c (t ∘ j.succAbove)
        (C.openInclusion _ _ (intersection_le U j.succAbove t) f)=
        ∑ i ∈ P.active K (hK.trans (intersection_le_ambient U t)),
          c (Matrix.vecCons i (t ∘ j.succAbove))
            (weightedConsTest C U P q i (t ∘ j.succAbove)
              (C.openInclusion _ _ (intersection_le U j.succAbove t) f)) :=
    rowPrimitive_finite C U P q c (t ∘ j.succAbove) K (hK.trans (intersection_le U j.succAbove t)) _ hf
  rw [coboundary_apply_test]
  simp_rw [hface,Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner (i : ι) : (∑ j : Fin (q+2),(-1 : ℤ)^j.val •
      c (Matrix.vecCons i (t ∘ j.succAbove))
        (weightedConsTest C U P q i (t ∘ j.succAbove)
          (C.openInclusion _ _ (intersection_le U j.succAbove t) f)))=
        c t (cutExtension C U P (intersection U t) (intersection_le_ambient U t) i f) := by
    rw [← weightedConsTest_tail C U P (q+1) i t f]
    have h := closed_cons_identity C U q c hc t i (weightedConsTest C U P (q+1) i t f)
    calc
      _ = ∑ j : Fin (q+2),(-1 : ℤ)^j.val • c (Matrix.vecCons i (t ∘ j.succAbove))
          (C.openInclusion _ _ (cons_face_le U i t j) (weightedConsTest C U P (q+1) i t f)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [weightedConsTest_face]
      _ = _ := h
  simp_rw [hinner]
  rw [← map_sum,sum_cutExtension C U P (intersection U t) (intersection_le_ambient U t) K hK f hf]

include P in
theorem rows_exact : (presheaf C).RowsExact U := by
  intro q c hc
  exact ⟨rowPrimitive C U P q c, coboundary_rowPrimitive C U P q c hc⟩

end ANNS.AlgebraicTestCech
