module

public import ANNS.ChapterI.ScalarExteriorProduct

/-! # Exterior multiplication by degree-zero forms

The shuffle normalization agrees exactly with ordinary coefficient pairing.
The proof cancels the factorial in full antisymmetrization, so it does not
introduce any convention as an additional assumption.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function

namespace ANNS.ExteriorProduct

variable {R E F G H : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    [IsAddTorsionFree H] {p : ℕ}

theorem wedgeFin_zero_right (B : F →ₗ[R] G →ₗ[R] H) (a : E [⋀^Fin p]→ₗ[R] F) (c : G) :
    wedgeFinLM B a (AlternatingMap.constOfIsEmpty R E (Fin 0) c)=
      (B.flip c).compAlternatingMap a := by
  have h := alternatization_rawFin_alternating B a (AlternatingMap.constOfIsEmpty R E (Fin 0) c)
  have hr : rawFinLM B a.toMultilinearMap
      (AlternatingMap.constOfIsEmpty R E (Fin 0) c).toMultilinearMap=
        (B.flip c).compMultilinearMap a.toMultilinearMap := by
    ext v
    rfl
  rw [hr,LinearMap.compMultilinearMap_alternatization,AlternatingMap.coe_alternatization] at h
  ext v
  apply (AddCommute.all _ _).eq_of_nsmul_eq_nsmul (Nat.factorial_ne_zero p)
  simpa only [Fintype.card_fin,Nat.factorial_zero,mul_one,Nat.add_zero,
    smul_apply,map_nsmul,LinearMap.compAlternatingMap_apply] using
    congrArg (fun b ↦ b v) h.symm

end ANNS.ExteriorProduct

namespace ANNS.ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℂ F] {p : ℕ}

theorem wedgeFin_const_zero (a : Form E F (Fin p)) (ℓ : F →L[ℂ] ℂ) :
    wedgeFinRealCLM a (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) ℓ)=
      (ℓ.restrictScalars ℝ).compContinuousAlternatingMap a := by
  have h := ExteriorProduct.wedgeFin_zero_right evaluationPairing a.toAlternatingMap ℓ
  ext v
  exact congrArg (fun b ↦ b v) h

end ANNS.ExteriorPairing
