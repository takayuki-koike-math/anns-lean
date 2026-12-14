module

public import ANNS.ChapterI.CechDeRhamPartition

/-! # Exact Cech rows by a constructed locally finite partition of unity

This proves the actual row primitive identity, including all restriction
maps and signs. No exactness or primitive is supplied as an external input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace
open scoped ContDiff Manifold Topology Classical

namespace ANNS.CechDeRham
open OpenEuclideanForms OpenFormRestriction

variable {E ι F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : ι → Opens E)

def evaluation {p q : ℕ} (t : Fin (q+1) → ι) (x : E) :
    Space (F := F) (intersection U t) p →ₗ[ℂ] (E [⋀^Fin p]→L[ℝ] F) :=
  (LinearMap.proj x).comp (space (F := F) (intersection U t) p).subtype

theorem coboundary_apply_at (p q : ℕ) (c : Cochain (F := F) U p q)
    (t : Fin (q+2) → ι) {x : E} (hx : x ∈ intersection U t) :
    coboundary U p q c t x=∑ i : Fin (q+2),(-1 : ℤ)^i.val • c (t ∘ i.succAbove) x := by
  rw [coboundary_apply]
  change evaluation U t x (∑ i : Fin (q+2),(-1 : ℤ)^i.val •
    restriction (intersection U t) (intersection U (t ∘ i.succAbove)) _ (c (t ∘ i.succAbove)))=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun a : E [⋀^Fin p]→L[ℝ] F ↦ ((-1 : ℤ)^i.val) • a)
    (restriction_apply (intersection U t) (intersection U (t ∘ i.succAbove))
      (intersection_le U i.succAbove t) (c (t ∘ i.succAbove)) hx)

theorem cons_omit_zero {q : ℕ} (i : ι) (t : Fin (q+1) → ι) :
    Matrix.vecCons i t ∘ (0 : Fin (q+2)).succAbove=t := rfl

theorem cons_omit_succ {q : ℕ} (i : ι) (t : Fin (q+1) → ι) (j : Fin (q+1)) :
    Matrix.vecCons i t ∘ j.succ.succAbove=Matrix.vecCons i (t ∘ j.succAbove) :=
  Fin.cons_comp_succ_succAbove i t j

theorem closed_cons_identity (p q : ℕ) (c : Cochain (F := F) U p (q+1))
    (hc : coboundary U p (q+1) c=0) (t : Fin (q+2) → ι)
    {x : E} (hx : x ∈ intersection U t) (i : ι) (hxi : x ∈ U i) :
    (∑ j : Fin (q+2),(-1 : ℤ)^j.val • c (Matrix.vecCons i (t ∘ j.succAbove)) x)=c t x := by
  have hxt : x ∈ intersection U (Matrix.vecCons i t) :=
    fun j ↦ Fin.cases hxi (fun k ↦ hx k) j
  have hz := congrArg (fun a : Cochain (F := F) U p (q+2) ↦ a (Matrix.vecCons i t) x) hc
  rw [coboundary_apply_at U p (q+1) c _ hxt,Fin.sum_univ_succ] at hz
  simp only [Fin.val_zero,pow_zero,one_smul,cons_omit_zero,
    Fin.val_succ,pow_succ,mul_smul,neg_one_smul,smul_neg,Finset.sum_neg_distrib] at hz
  have htail : (∑ j : Fin (q+2),(-1 : ℤ)^j.val • c (Matrix.vecCons i t ∘ j.succ.succAbove) x)=
      ∑ j : Fin (q+2),(-1 : ℤ)^j.val • c (Matrix.vecCons i (t ∘ j.succAbove)) x := by
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun a : E [⋀^Fin p]→L[ℝ] F ↦ ((-1 : ℤ)^j.val) • a)
      (congrArg (fun s : Fin (q+2) → ι ↦ c s x) (cons_omit_succ i t j))
  rw [htail] at hz
  exact (sub_eq_zero.mp (by simpa only [sub_eq_add_neg,Pi.zero_apply,OpenEuclideanForms.zero_apply] using hz)).symm

variable [FiniteDimensional ℝ E]

theorem rowPrimitive_apply_finite (p q : ℕ) (c : Cochain (F := F) U p (q+1))
    (t : Fin (q+1) → ι) {x : E} (hx : x ∈ intersection U t) (hxW : x ∈ ambient U) :
    rowPrimitive U p q c t x=∑ i ∈ (partition U).finsupport ⟨x,hxW⟩,
      (partition U) i ⟨x,hxW⟩ • c (Matrix.vecCons i t) x := by
  rw [rowPrimitive_apply U p q c t hx]
  exact ((partition U).sum_finsupport_smul_eq_finsum ⟨x,hxW⟩
    (fun i y ↦ c (Matrix.vecCons i t) y)).symm

theorem coboundary_rowPrimitive (p q : ℕ) (c : Cochain (F := F) U p (q+1))
    (hc : coboundary U p (q+1) c=0) :
    coboundary U p q (rowPrimitive U p q c)=c := by
  funext t
  apply ext_of_eqOn (intersection U t)
  intro x hx
  have hxW := intersection_le_ambient U t hx
  rw [coboundary_apply_at U p q _ t hx]
  simp_rw [rowPrimitive_apply_finite U p q c _ (intersection_le U _ t hx) hxW,
    Finset.smul_sum,smul_comm (_ : ℤ) (_ : ℝ)]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i ∈ (partition U).finsupport ⟨x,hxW⟩,(partition U) i ⟨x,hxW⟩ • c t x := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.smul_sum]
      have hxi : x ∈ U i := partition_subordinate U i
        (subset_tsupport _ (((partition U).mem_finsupport ⟨x,hxW⟩).mp hi))
      rw [closed_cons_identity U p q c hc t hx i hxi]
    _ = c t x := by
      rw [← Finset.sum_smul,(partition U).sum_finsupport ⟨x,hxW⟩ (mem_univ _),one_smul]

theorem row_exact (p q : ℕ) :
    (coboundary (F := F) U p q).range=(coboundary U p (q+1)).ker := by
  ext c
  constructor
  · rintro ⟨b,rfl⟩
    exact LinearMap.congr_fun (coboundary_square U p q) b
  · intro hc
    exact ⟨rowPrimitive U p q c,coboundary_rowPrimitive U p q c hc⟩

end ANNS.CechDeRham
