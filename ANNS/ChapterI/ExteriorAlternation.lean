module

public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.Alternating.DomCoprod

/-! # Normalization of exterior differentiation and full antisymmetrization

The exterior derivative alternates a derivative slot against an already
alternating tail. Its comparison with full antisymmetrization has factor n!.
This is proved by the actual permutation decomposition, with its sign.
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

theorem alternating_tail_sum (n : ℕ) (f : E → E [⋀^Fin n]→ₗ[R] F)
    (v : Fin (n+1) → E) :
    (∑ σ : Perm (Fin (n+1)),σ.sign • f (v (σ 0)) (fun j ↦ v (σ j.succ)))=
      n.factorial • ∑ i : Fin (n+1),((-1 : ℤ)^i.val) • f (v i) (i.removeNth v) := by
  classical
  cases n with
  | zero =>
    simp
    exact congrArg (f (v 0)) (funext fun i ↦ Fin.elim0 i)
  | succ n =>
    rw [← Equiv.sum_comp (Perm.decomposeFin' (n := n)).symm]
    simp only [Fintype.sum_prod_type,Perm.decomposeFin'_symm,Perm.sign_decomposeFin'Symm,
      Perm.decomposeFin'Symm_zero,Perm.decomposeFin'Symm_succ,mul_smul]
    have H (i : Fin (n+2)) (σ : Perm (Fin (n+1))) :
        f (v i) (fun j ↦ v (i.succAbove (σ j)))=σ.sign • f (v i) (i.removeNth v) :=
      (f (v i)).map_perm (i.removeNth v) σ
    simp only [H,smul_smul,Int.units_mul_self,one_smul,Finset.sum_const,Finset.card_univ,
      Fintype.card_perm,Fintype.card_fin]
    simp only [Finset.smul_sum,Units.smul_def,Units.val_pow_eq_pow_val,Units.val_neg,
      Units.val_one]

theorem alternatization_uncurryLeft {n : ℕ} (f : E →ₗ[R] E [⋀^Fin n]→ₗ[R] F) :
    ((AlternatingMap.toMultilinearMapLM.comp f).uncurryLeft).alternatization=
      n.factorial • AlternatingMap.alternatizeUncurryFin f := by
  ext v
  rw [MultilinearMap.alternatization_apply]
  change (∑ σ : Perm (Fin (n+1)),σ.sign • f (v (σ 0)) (fun j ↦ v (σ j.succ)))=
    n.factorial • AlternatingMap.alternatizeUncurryFin f v
  rw [AlternatingMap.alternatizeUncurryFin_apply]
  exact alternating_tail_sum n f v

theorem alternatization_domPerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : (ι → E) →ₘₗ[R] F) (τ : Perm ι) :
    (m.domDomCongr τ).alternatization=τ.sign • m.alternatization := by
  ext v
  simp only [MultilinearMap.alternatization_apply,MultilinearMap.domDomCongr_apply,
    smul_apply]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight τ)]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  change (σ.sign • m fun i ↦ v (σ (τ i)))=
    τ.sign • (σ*τ).sign • m (fun i ↦ v ((σ*τ) i))
  rw [map_mul,mul_smul,smul_comm τ.sign σ.sign,smul_smul τ.sign τ.sign,
    Int.units_mul_self,one_smul]
  rfl

theorem alternatization_domEquiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (m : (ι → E) →ₘₗ[R] F) (e : ι ≃ κ) :
    (m.domDomCongr e).alternatization=m.alternatization.domDomCongr e := by
  ext v
  simp only [MultilinearMap.alternatization_apply,MultilinearMap.domDomCongr_apply,
    AlternatingMap.domDomCongr_apply]
  rw [← Equiv.sum_comp e.permCongr]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Perm.sign_permCongr,Equiv.permCongr_apply]
  congr 2
  funext i
  simp

end ANNS.ExteriorAlternation
