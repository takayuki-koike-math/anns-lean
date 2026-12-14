module

public import ANNS.ChapterI.BundleCechCurrents

/-! # Exact positive Cech rows for actual LF currents

The primitive is the constructed locally finite weighted current sum.
The proof evaluates on a fixed compact support, where all sums are finite.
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
open BundleOpenCurrent NativeCechForms BundleCoverSplitting

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : SmoothBundle.CoordinateCover (E := E) (r := r) B) (U : ι → Opens M)

theorem cochain_eval_congr {q : ℕ} (c : Cochain C U q) {t s : Fin (q+1) → ι}
    (h : t=s) (f : C.OpenTestSpace (intersection U t)) (g : C.OpenTestSpace (intersection U s))
    (hfg : f.val=g.val) : c t f=c s g := by
  subst s
  exact congrArg (c t) (Subtype.ext hfg)

theorem cons_omit_zero {q : ℕ} (i : ι) (t : Fin (q+1) → ι) :
    Matrix.vecCons i t ∘ (0 : Fin (q+2)).succAbove=t := rfl

theorem cons_omit_succ {q : ℕ} (i : ι) (t : Fin (q+1) → ι) (j : Fin (q+1)) :
    Matrix.vecCons i t ∘ j.succ.succAbove=Matrix.vecCons i (t ∘ j.succAbove) :=
  Fin.cons_comp_succ_succAbove i t j

theorem cons_tail_le {q : ℕ} (i : ι) (t : Fin (q+1) → ι) :
    intersection U (Matrix.vecCons i t) ≤ intersection U t := fun _ hx j ↦ hx j.succ

theorem cons_face_le {q : ℕ} (i : ι) (t : Fin (q+2) → ι) (j : Fin (q+2)) :
    intersection U (Matrix.vecCons i t) ≤ intersection U (Matrix.vecCons i (t ∘ j.succAbove)) := by
  intro x hx k
  exact Fin.cases (hx 0) (fun l ↦ hx (j.succAbove l).succ) k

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
  exact (sub_eq_zero.mp (by simpa only [sub_eq_add_neg,Pi.zero_apply,zero_apply] using hz)).symm

variable [T2Space M] (P : ManifoldCoverPartition.Partition (E := E) U)

def weightedConsTest (q : ℕ) (i : ι) (t : Fin (q+1) → ι) :
    C.OpenTestSpace (intersection U t) →L[ℂ] C.OpenTestSpace (intersection U (Matrix.vecCons i t)) :=
  (consTest C U q i t).comp (cut C U P (intersection U t) (intersection_le_ambient U t) i)

theorem weightedConsTest_face (q : ℕ) (i : ι) (t : Fin (q+2) → ι) (j : Fin (q+2))
    (f : C.OpenTestSpace (intersection U t)) :
    C.openInclusion _ _ (cons_face_le U i t j) (weightedConsTest C U P (q+1) i t f)=
      weightedConsTest C U P q i (t ∘ j.succAbove)
        (C.openInclusion _ _ (intersection_le U j.succAbove t) f) := by
  apply C.openTest_ext
  intro x
  change C.glue (cut C U P (intersection U t) (intersection_le_ambient U t) i f).val x=
    C.glue (cut C U P (intersection U (t ∘ j.succAbove)) (intersection_le_ambient U (t ∘ j.succAbove)) i
      (C.openInclusion _ _ (intersection_le U j.succAbove t) f)).val x
  rw [cut_glue,cut_glue]
  rfl

theorem weightedConsTest_tail (q : ℕ) (i : ι) (t : Fin (q+1) → ι)
    (f : C.OpenTestSpace (intersection U t)) :
    C.openInclusion _ _ (cons_tail_le U i t) (weightedConsTest C U P q i t f)=
      cutExtension C U P (intersection U t) (intersection_le_ambient U t) i f := rfl

theorem coboundary_rowPrimitive (q : ℕ) (c : Cochain C U (q+1))
    (hc : coboundary C U (q+1) c=0) : coboundary C U q (rowPrimitive C U P q c)=c := by
  funext t
  apply ContinuousLinearMap.ext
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
theorem row_exact (q : ℕ) : (coboundary C U q).range=(coboundary C U (q+1)).ker := by
  ext c
  constructor
  · rintro ⟨b,rfl⟩
    exact LinearMap.congr_fun (coboundary_square C U q) b
  · intro hc
    exact ⟨rowPrimitive C U P q c,coboundary_rowPrimitive C U P q c hc⟩

end ANNS.BundleCechCurrents
