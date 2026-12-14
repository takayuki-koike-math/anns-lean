module

public import ANNS.ChapterI.NativeCechPartition

/-! # I.8.54: positive native Cech rows are exact

The actual locally finite weighted primitive satisfies delta b = c on
every closed cochain. This includes nontrivial bundles, arbitrary covers,
and empty intersections; neither finite covers nor exactness are inputs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold Simplicial BigOperators Classical

namespace ANNS.NativeCechForms
open BundleConnection.Primal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    {ι : Type*} (U : ι → Opens M)

theorem cons_omit_zero {q : ℕ} (i : ι) (t : Fin (q+1) → ι) :
    Matrix.vecCons i t ∘ (0 : Fin (q+2)).succAbove=t := rfl

theorem cons_omit_succ {q : ℕ} (i : ι) (t : Fin (q+1) → ι) (j : Fin (q+1)) :
    Matrix.vecCons i t ∘ j.succ.succAbove=Matrix.vecCons i (t ∘ j.succAbove) :=
  Fin.cons_comp_succ_succAbove i t j

theorem closed_cons_identity (p q : ℕ) (c : Cochain A U p (q+1))
    (hc : coboundary A U p (q+1) c=0) (t : Fin (q+2) → ι)
    {x : M} (hx : x ∈ intersection U t) (i : ι) (hxi : x ∈ U i) :
    (∑ j : Fin (q+2),(-1 : ℤ)^j.val • (c (Matrix.vecCons i (t ∘ j.succAbove))).val x)=(c t).val x := by
  have hxt : x ∈ intersection U (Matrix.vecCons i t) :=
    fun j ↦ Fin.cases hxi (fun k ↦ hx k) j
  have hz := congrArg (fun a : Cochain A U p (q+2) ↦ (a (Matrix.vecCons i t)).val x) hc
  rw [coboundary_apply_at A U p (q+1) c _ hxt,Fin.sum_univ_succ] at hz
  simp only [Fin.val_zero,pow_zero,one_smul,cons_omit_zero,
    Fin.val_succ,pow_succ,mul_smul,neg_one_smul,smul_neg,Finset.sum_neg_distrib] at hz
  have htail : (∑ j : Fin (q+2),(-1 : ℤ)^j.val • (c (Matrix.vecCons i t ∘ j.succ.succAbove)).val x)=
      ∑ j : Fin (q+2),(-1 : ℤ)^j.val • (c (Matrix.vecCons i (t ∘ j.succAbove))).val x := by
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun a : (TangentSpace 𝓘(ℝ,E) x) [⋀^Fin p]→L[ℝ] B x ↦ ((-1 : ℤ)^j.val) • a)
      (congrArg (fun s : Fin (q+2) → ι ↦ (c s).val x) (cons_omit_succ i t j))
  rw [htail] at hz
  exact (sub_eq_zero.mp (by simpa only [sub_eq_add_neg,Pi.zero_apply,Submodule.coe_zero] using hz)).symm

variable [T2Space M] [SigmaCompactSpace M]

theorem rowPrimitive_apply_finite (p q : ℕ) (c : Cochain A U p (q+1))
    (t : Fin (q+1) → ι) {x : M} (hx : x ∈ intersection U t) (hxW : x ∈ ambient U) :
    (rowPrimitive A U p q c t).val x=∑ i ∈ (partition (E := E) U).finsupport ⟨x,hxW⟩,
      (partition (E := E) U) i ⟨x,hxW⟩ • (c (Matrix.vecCons i t)).val x := by
  rw [rowPrimitive_apply A U p q c t hx]
  exact ((partition (E := E) U).sum_finsupport_smul_eq_finsum ⟨x,hxW⟩
    (fun i (_ : ambient U) ↦ (c (Matrix.vecCons i t)).val x)).symm

theorem coboundary_rowPrimitive (p q : ℕ) (c : Cochain A U p (q+1))
    (hc : coboundary A U p (q+1) c=0) :
    coboundary A U p q (rowPrimitive A U p q c)=c := by
  funext t
  apply Open.ext A
  intro x hx
  have hxW := intersection_le_ambient U t hx
  rw [coboundary_apply_at A U p q _ t hx]
  simp_rw [rowPrimitive_apply_finite A U p q c _ (intersection_le U _ t hx) hxW,
    Finset.smul_sum,smul_comm (_ : ℤ) (_ : ℝ)]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i ∈ (partition (E := E) U).finsupport ⟨x,hxW⟩,
        (partition (E := E) U) i ⟨x,hxW⟩ • (c t).val x := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.smul_sum]
      have hxi : x ∈ U i := partition_subordinate (E := E) U i
        (subset_tsupport _ (((partition (E := E) U).mem_finsupport ⟨x,hxW⟩).mp hi))
      rw [closed_cons_identity A U p q c hc t hx i hxi]
    _ = (c t).val x := by
      rw [← Finset.sum_smul,(partition (E := E) U).sum_finsupport ⟨x,hxW⟩ (mem_univ _),one_smul]

theorem row_exact (p q : ℕ) :
    (coboundary A U p q).range=(coboundary A U p (q+1)).ker := by
  ext c
  constructor
  · rintro ⟨b,rfl⟩
    exact LinearMap.congr_fun (coboundary_square A U p q) b
  · intro hc
    exact ⟨rowPrimitive A U p q c,coboundary_rowPrimitive A U p q c hc⟩

end ANNS.NativeCechForms
