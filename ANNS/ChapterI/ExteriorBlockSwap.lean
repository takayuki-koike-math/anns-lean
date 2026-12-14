module

public import ANNS.ChapterI.ExteriorProductFin

/-! # Graded symmetry of the normalized exterior product

Interchanging two ordered blocks is the p-th power of the cyclic shift.
The sign follows from mathlib's sign of finRotate. Alternatization cancels
both factorials for torsion-free output coefficients.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function

namespace ANNS.ExteriorProduct
open Equiv

variable {p q : ℕ}

def blockSwap (p q : ℕ) : Perm (Fin (p+q)) := finRotate (p+q) ^ p

theorem rotate_val {n : ℕ} (k : ℕ) (i : Fin n) :
    ((finRotate n ^ k) i).val=(i.val+k)%n := by
  let : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply,finRotate_apply,Fin.val_add,ih,
      show (1 : Fin n).val=1%n by exact Fin.val_ofNat n 1,← Nat.add_mod,Nat.add_assoc]

theorem swap_left (i : Fin q) :
    blockSwap p q (finCongr (Nat.add_comm q p) (Fin.castAdd p i))=Fin.natAdd p i := by
  apply Fin.ext
  unfold blockSwap
  rw [rotate_val]
  change (i.val+p)%(p+q)=p+i.val
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem swap_right (i : Fin p) :
    blockSwap p q (finCongr (Nat.add_comm q p) (Fin.natAdd q i))=Fin.castAdd q i := by
  apply Fin.ext
  unfold blockSwap
  rw [rotate_val]
  change (q+i.val+p)%(p+q)=i.val
  rw [show q+i.val+p=i.val+(p+q) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem blockSwap_sign (p q : ℕ) : (blockSwap p q).sign=(-1)^(p*q) := by
  rw [blockSwap,map_pow,sign_finRotate,← pow_mul,Nat.mul_comm _ p]
  cases p with
  | zero => simp
  | succ p =>
    rw [show p+1+q-1=p+q by omega,Nat.mul_add,pow_add,
      show (-1 : ℤˣ)^((p+1)*p)=1 by
        rw [Nat.mul_comm]
        exact (Nat.even_mul_succ_self p).neg_one_pow,one_mul]

variable {R E F G H : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]

theorem rawFin_flip (B : F →ₗ[R] G →ₗ[R] H)
    (a : (Fin p → E) →ₘₗ[R] F) (b : (Fin q → E) →ₘₗ[R] G) :
    rawFinLM B a b=((rawFinLM B.flip b a).domDomCongr
      (finCongr (Nat.add_comm q p))).domDomCongr (blockSwap p q) := by
  ext v
  simp only [rawFinLM_apply,MultilinearMap.domDomCongr_apply,LinearMap.flip_apply]
  congr 2
  · exact congrArg a (funext fun i ↦ congrArg v (swap_right i).symm)
  · exact funext fun j ↦ congrArg v (swap_left j).symm

theorem wedgeFin_flip [IsAddTorsionFree H] (B : F →ₗ[R] G →ₗ[R] H)
    (a : E [⋀^Fin p]→ₗ[R] F) (b : E [⋀^Fin q]→ₗ[R] G) :
    wedgeFinLM B a b=((-1 : ℤ)^(p*q)) • (wedgeFinLM B.flip b a).domDomCongr
      (finCongr (Nat.add_comm q p)) := by
  have hh := alternatization_rawFin_alternating B a b
  rw [rawFin_flip,ExteriorAlternation.alternatization_domPerm,blockSwap_sign,
    ExteriorAlternation.alternatization_domEquiv,alternatization_rawFin_alternating,
    Nat.mul_comm q.factorial] at hh
  ext v
  apply (AddCommute.all _ _).eq_of_nsmul_eq_nsmul
    (Nat.mul_ne_zero (Nat.factorial_ne_zero p) (Nat.factorial_ne_zero q))
  simpa only [smul_apply,AlternatingMap.domDomCongr_apply,Units.smul_def,
    Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,
    smul_comm ((-1 : ℤ)^(p*q))] using congrArg (fun t ↦ t v) hh.symm

end ANNS.ExteriorProduct
