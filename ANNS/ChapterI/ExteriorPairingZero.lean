module

public import ANNS.ChapterI.ExteriorProductUnit

/-! # The left degree-zero exterior pairing is coefficient evaluation

This proves the normalization used when a parallel section is integrated
against a dual top-degree test form, including dimension zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
open Function Equiv

namespace ANNS.ExteriorProduct

variable {R E F G H : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    [IsAddTorsionFree H] {p : ℕ}

theorem wedgeFin_zero_left_apply (B : F →ₗ[R] G →ₗ[R] H) (c : F)
    (a : E [⋀^Fin p]→ₗ[R] G) (v : Fin (0+p) → E) :
    wedgeFinLM B (AlternatingMap.constOfIsEmpty R E (Fin 0) c) a v=
      B c (a (fun j ↦ v (Fin.natAdd 0 j))) := by
  let b := ((B c).compAlternatingMap a).domDomCongr (finCongr (Nat.zero_add p)).symm
  have hr : rawFinLM B (AlternatingMap.constOfIsEmpty R E (Fin 0) c).toMultilinearMap
      a.toMultilinearMap=b.toMultilinearMap := by
    ext w
    change B c (a (fun j ↦ w (Fin.natAdd 0 j)))=B c (a (w ∘ (finCongr (Nat.zero_add p)).symm))
    congr 2
    funext j
    apply congrArg w
    apply Fin.ext
    simp
  have h := alternatization_rawFin_alternating B (AlternatingMap.constOfIsEmpty R E (Fin 0) c) a
  rw [hr,AlternatingMap.coe_alternatization] at h
  have hv := congrArg (fun z ↦ z v) h
  have he : wedgeFinLM B (AlternatingMap.constOfIsEmpty R E (Fin 0) c) a v=b v := by
    apply (AddCommute.all _ _).eq_of_nsmul_eq_nsmul (Nat.factorial_ne_zero p)
    simpa only [Fintype.card_fin,Nat.zero_add,Nat.factorial_zero,one_mul,smul_apply] using hv.symm
  rw [he]
  change B c (a (v ∘ (finCongr (Nat.zero_add p)).symm))=B c (a (fun j ↦ v (Fin.natAdd 0 j)))
  congr 2
  funext j
  apply congrArg v
  apply Fin.ext
  simp

end ANNS.ExteriorProduct

namespace ANNS.ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℂ F] {p : ℕ}

theorem wedgeFin_zero_const_apply (c : F) (a : Form E (F →L[ℂ] ℂ) (Fin p))
    (v : Fin (0+p) → E) :
    wedgeFinRealCLM (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c) a v=
      a (fun j ↦ v (Fin.natAdd 0 j)) c :=
  ExteriorProduct.wedgeFin_zero_left_apply evaluationPairing c a.toAlternatingMap v

theorem wedge_zero_const_apply (c : F) (a : Form E (F →L[ℂ] ℂ) (Fin p))
    (v : Fin 0 ⊕ Fin p → E) :
    wedgeAlgebraic (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c) a v=
      a (v ∘ Sum.inr) c := by
  have h := wedgeFin_zero_const_apply c a (v ∘ finSumFinEquiv.symm)
  convert h using 1
  · change wedgeAlgebraic _ a v=wedgeAlgebraic _ a ((v ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv)
    congr 1
    funext i
    simp
  · congr 1
    apply congrArg a
    funext i
    change v (Sum.inr i)=v (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i)))
    rw [Equiv.symm_apply_apply]

end ANNS.ExteriorPairing
