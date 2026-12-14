module

public import ANNS.ChapterI.ExteriorProductAlgebra

/-! # Ordered finite slots for bilinear exterior products

The sum-indexed shuffle product is transported to the usual ordered Fin slots.
The derivative slot is retained explicitly in the left-block comparison.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Function Equiv TensorProduct

namespace ANNS.ExteriorProduct

variable {R E F G H : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    {p q : ℕ}

def rawFinLM (B : F →ₗ[R] G →ₗ[R] H) :
    ((Fin p → E) →ₘₗ[R] F) →ₗ[R] ((Fin q → E) →ₘₗ[R] G) →ₗ[R]
      (Fin (p+q) → E) →ₘₗ[R] H :=
  LinearMap.mk₂ R (fun a b ↦ (raw B a b).domDomCongr finSumFinEquiv)
    (by intros; ext v; simp [raw_apply])
    (by intros; ext v; simp [raw_apply])
    (by intros; ext v; simp [raw_apply])
    (by intros; ext v; simp [raw_apply])

theorem rawFinLM_apply (B : F →ₗ[R] G →ₗ[R] H) (a : (Fin p → E) →ₘₗ[R] F)
    (b : (Fin q → E) →ₘₗ[R] G) (v : Fin (p+q) → E) :
    rawFinLM B a b v=B (a (fun i ↦ v (Fin.castAdd q i))) (b (fun j ↦ v (Fin.natAdd p j))) := rfl

def wedgeFinLM (B : F →ₗ[R] G →ₗ[R] H) :
    (E [⋀^Fin p]→ₗ[R] F) →ₗ[R] (E [⋀^Fin q]→ₗ[R] G) →ₗ[R]
      E [⋀^Fin (p+q)]→ₗ[R] H :=
  LinearMap.mk₂ R (fun a b ↦ (wedge B a b).domDomCongr finSumFinEquiv)
    (by intro a a' b; rw [wedge_add_left]; rfl)
    (by intro c a b; rw [wedge_smul_left]; rfl)
    (by intro a b b'; rw [wedge_add_right]; rfl)
    (by intro c a b; rw [wedge_smul_right]; rfl)

theorem alternatization_rawFin (B : F →ₗ[R] G →ₗ[R] H)
    (a : (Fin p → E) →ₘₗ[R] F) (b : (Fin q → E) →ₘₗ[R] G) :
    (rawFinLM B a b).alternatization=wedgeFinLM B a.alternatization b.alternatization := by
  change ((raw B a b).domDomCongr finSumFinEquiv).alternatization=_
  rw [ExteriorAlternation.alternatization_domEquiv,alternatization_raw]
  rfl

theorem alternatization_rawFin_alternating (B : F →ₗ[R] G →ₗ[R] H)
    (a : E [⋀^Fin p]→ₗ[R] F) (b : E [⋀^Fin q]→ₗ[R] G) :
    (rawFinLM B a.toMultilinearMap b.toMultilinearMap).alternatization=
      (p.factorial*q.factorial) • wedgeFinLM B a b := by
  rw [alternatization_rawFin,AlternatingMap.coe_alternatization,AlternatingMap.coe_alternatization]
  simp only [Fintype.card_fin,map_nsmul,LinearMap.smul_apply,smul_smul,Nat.mul_comm]

def leftSumEquiv (p q : ℕ) : Fin (p+1) ⊕ Fin q ≃ Fin (p+q+1) :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem leftSumEquiv_left (i : Fin (p+1)) :
    leftSumEquiv p q (Sum.inl i)=⟨i.val,by omega⟩ := rfl

theorem leftSumEquiv_right (j : Fin q) :
    leftSumEquiv p q (Sum.inr j)=⟨p+1+j.val,by omega⟩ := rfl

theorem uncurry_rawFin_left (B : F →ₗ[R] G →ₗ[R] H)
    (f : E →ₗ[R] (Fin p → E) →ₘₗ[R] F) (b : (Fin q → E) →ₘₗ[R] G) :
    (((rawFinLM B).flip b).comp f).uncurryLeft=
      (raw B f.uncurryLeft b).domDomCongr (leftSumEquiv p q) := by
  ext v
  simp only [LinearMap.uncurryLeft_apply,LinearMap.comp_apply,LinearMap.flip_apply,
    rawFinLM_apply,MultilinearMap.domDomCongr_apply,raw_apply,comp_apply]
  congr 2
  funext j
  apply congrArg v
  apply Fin.ext
  change p+j.val+1=p+1+j.val
  omega

def rightSumEquiv (p q : ℕ) : Fin p ⊕ Fin (q+1) ≃ Fin (p+q+1) :=
  finSumFinEquiv.trans (finCongr (by omega))

def moveDerivative (p q : ℕ) : Perm (Fin (p+q+1)) :=
  Fin.cycleRange ⟨p,by omega⟩

theorem moveDerivative_sign : (moveDerivative p q).sign=(-1)^p :=
  Fin.sign_cycleRange _

theorem moveDerivative_left (i : Fin p) :
    moveDerivative p q (rightSumEquiv p q (Sum.inl i))=(Fin.castAdd q i).succ := by
  apply Fin.ext
  exact Fin.coe_cycleRange_of_lt (show rightSumEquiv p q (Sum.inl i) < (⟨p,by omega⟩ : Fin (p+q+1)) from i.isLt)

theorem moveDerivative_middle :
    moveDerivative p q (rightSumEquiv p q (Sum.inr 0))=0 := by
  change Fin.cycleRange ⟨p,by omega⟩ ⟨p+0,_⟩=0
  exact Fin.cycleRange_self _

theorem moveDerivative_right (j : Fin q) :
    moveDerivative p q (rightSumEquiv p q (Sum.inr j.succ))=(Fin.natAdd p j).succ := by
  change Fin.cycleRange ⟨p,by omega⟩ (rightSumEquiv p q (Sum.inr j.succ))=_
  rw [Fin.cycleRange_of_gt (show (⟨p,by omega⟩ : Fin (p+q+1)) < rightSumEquiv p q (Sum.inr j.succ) by
    change p < p+(j.val+1)
    omega)]
  rfl

theorem uncurry_rawFin_right (B : F →ₗ[R] G →ₗ[R] H)
    (a : (Fin p → E) →ₘₗ[R] F) (g : E →ₗ[R] (Fin q → E) →ₘₗ[R] G) :
    ((rawFinLM B a).comp g).uncurryLeft=
      ((raw B a g.uncurryLeft).domDomCongr (rightSumEquiv p q)).domDomCongr (moveDerivative p q) := by
  ext v
  simp only [LinearMap.uncurryLeft_apply,LinearMap.comp_apply,
    rawFinLM_apply,MultilinearMap.domDomCongr_apply,raw_apply,comp_apply,Fin.tail_def]
  change B (a (fun i ↦ v (Fin.castAdd q i).succ)) ((g (v 0)) (fun j ↦ v (Fin.natAdd p j).succ))=
    B (a (fun i ↦ v (moveDerivative p q (rightSumEquiv p q (Sum.inl i)))))
      ((g (v (moveDerivative p q (rightSumEquiv p q (Sum.inr 0)))))
        (fun j ↦ v (moveDerivative p q (rightSumEquiv p q (Sum.inr j.succ)))))
  apply congrArg₂ (fun x y ↦ B x y)
  · apply congrArg a
    funext i
    exact congrArg v (moveDerivative_left (p := p) (q := q) i).symm
  · apply congrArg₂ (fun u w ↦ g u w)
    · exact congrArg v (moveDerivative_middle (p := p) (q := q)).symm
    · funext j
      exact congrArg v (moveDerivative_right (p := p) (q := q) j).symm

end ANNS.ExteriorProduct
