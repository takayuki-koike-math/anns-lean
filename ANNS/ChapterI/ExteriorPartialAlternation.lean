module

public import ANNS.ChapterI.ExteriorAlternation

/-! # Absorbing partial alternation into full alternation

The derivative slot is fixed while the remaining slots are alternated. A
second, full alternation absorbs this operation with the exact factor n!.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Function Equiv

namespace ANNS.ExteriorAlternation

variable {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F]

def alternatizationLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ((ι → E) →ₘₗ[R] F) →ₗ[R] E [⋀^ι]→ₗ[R] F where
  toFun m := m.alternatization
  map_add' := MultilinearMap.alternatization.map_add
  map_smul' r m := by
    ext v
    simp only [MultilinearMap.alternatization_apply,MultilinearMap.domDomCongr_apply,
      smul_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    exact smul_comm _ _ _

def fixFirstPerm {n : ℕ} (τ : Perm (Fin n)) : Perm (Fin (n+1)) :=
  Perm.decomposeFin.symm (0,τ)

theorem fixFirstPerm_zero {n : ℕ} (τ : Perm (Fin n)) : fixFirstPerm τ 0=0 := by
  exact Perm.decomposeFin_symm_apply_zero 0 τ

theorem fixFirstPerm_succ {n : ℕ} (τ : Perm (Fin n)) (i : Fin n) :
    fixFirstPerm τ i.succ=(τ i).succ := by
  simp [fixFirstPerm,Perm.decomposeFin_symm_apply_succ]

theorem fixFirstPerm_sign {n : ℕ} (τ : Perm (Fin n)) : (fixFirstPerm τ).sign=τ.sign := by
  simp [fixFirstPerm,Perm.decomposeFin.symm_sign]

theorem alternatization_partial_tail {n : ℕ} (m : (Fin (n+1) → E) →ₘₗ[R] F) :
    (∑ τ : Perm (Fin n),τ.sign • m.domDomCongr (fixFirstPerm τ)).alternatization=
      n.factorial • m.alternatization := by
  classical
  have hs (s : ℤˣ) (a : (Fin (n+1) → E) →ₘₗ[R] F) :
      (s • a).alternatization=s • a.alternatization :=
    map_zsmul MultilinearMap.alternatization (s : ℤ) a
  simp only [map_sum,hs,alternatization_domPerm,fixFirstPerm_sign,
    smul_smul,Int.units_mul_self,one_smul,Finset.sum_const,
    Finset.card_univ,Fintype.card_perm,Fintype.card_fin]

theorem uncurryLeft_alternatization {n : ℕ}
    (f : E →ₗ[R] (Fin n → E) →ₘₗ[R] F) :
    ((AlternatingMap.toMultilinearMapLM.comp ((alternatizationLM (Fin n)).comp f)).uncurryLeft)=
      ∑ τ : Perm (Fin n),τ.sign • f.uncurryLeft.domDomCongr (fixFirstPerm τ) := by
  ext v
  simp only [LinearMap.uncurryLeft_apply,LinearMap.comp_apply,AlternatingMap.toMultilinearMapLM_apply,
    sum_apply,smul_apply,MultilinearMap.domDomCongr_apply]
  change (f (v 0)).alternatization (Fin.tail v)=_
  rw [MultilinearMap.alternatization_apply]
  apply Finset.sum_congr rfl
  intro τ _
  change (τ.sign • f (v 0) (fun j ↦ v (τ j).succ))=
    τ.sign • f (v (fixFirstPerm τ 0)) (fun j ↦ v (fixFirstPerm τ j.succ))
  rw [fixFirstPerm_zero]
  congr 2

theorem alternatization_uncurryLeft_partial {n : ℕ}
    (f : E →ₗ[R] (Fin n → E) →ₘₗ[R] F) :
    ((AlternatingMap.toMultilinearMapLM.comp ((alternatizationLM (Fin n)).comp f)).uncurryLeft).alternatization=
      n.factorial • f.uncurryLeft.alternatization := by
  rw [uncurryLeft_alternatization,alternatization_partial_tail]

/-- After cancellation of the exact factorial, differentiating an alternating
tail is the same as fully alternating the uncurried map. -/
theorem alternatizeUncurryFin_alternatization [IsAddTorsionFree F] {n : ℕ}
    (f : E →ₗ[R] (Fin n → E) →ₘₗ[R] F) :
    AlternatingMap.alternatizeUncurryFin ((alternatizationLM (Fin n)).comp f)=
      f.uncurryLeft.alternatization := by
  have h := alternatization_uncurryLeft_partial f
  rw [alternatization_uncurryLeft] at h
  ext v
  apply (AddCommute.all _ _).eq_of_nsmul_eq_nsmul (Nat.factorial_ne_zero n)
  exact congrArg (fun a ↦ a v) h

end ANNS.ExteriorAlternation
