module

public import ANNS.ChapterI.ExteriorBlockSwap

/-! # Associativity for compatible bilinear products on alternating forms

Both parenthesizations give the same trilinear product before normalization.
Alternatization and cancellation of p!q!r! give the result in every degree.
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

variable {R E F G H T U V : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    [AddCommGroup T] [Module R T] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] {p q r : ℕ}
    (B : F →ₗ[R] G →ₗ[R] T) (C : T →ₗ[R] H →ₗ[R] V)
    (D : G →ₗ[R] H →ₗ[R] U) (L : F →ₗ[R] U →ₗ[R] V)
    (h : ∀ x y z,C (B x y) z=L x (D y z))

include h in
theorem rawFin_assoc (a : (Fin p → E) →ₘₗ[R] F) (b : (Fin q → E) →ₘₗ[R] G)
    (c : (Fin r → E) →ₘₗ[R] H) :
    rawFinLM C (rawFinLM B a b) c =
      (rawFinLM L a (rawFinLM D b c)).domDomCongr (finCongr (Nat.add_assoc p q r).symm) := by
  ext v
  simp only [rawFinLM_apply,MultilinearMap.domDomCongr_apply,h]
  have he (j : Fin r) : Fin.natAdd (p+q) j=
      finCongr (Nat.add_assoc p q r).symm (Fin.natAdd p (Fin.natAdd q j)) := by
    apply Fin.ext
    exact Nat.add_assoc p q j.val
  exact congrArg (fun t ↦ L (a (fun i ↦ v (Fin.castAdd r (Fin.castAdd q i))))
    (D (b (fun i ↦ v (Fin.castAdd r (Fin.natAdd p i)))) (c t)))
    (funext fun j ↦ congrArg v (he j))

include h in
theorem wedgeFin_assoc [IsAddTorsionFree V] (a : E [⋀^Fin p]→ₗ[R] F)
    (b : E [⋀^Fin q]→ₗ[R] G) (c : E [⋀^Fin r]→ₗ[R] H) :
    wedgeFinLM C (wedgeFinLM B a b) c =
      (wedgeFinLM L a (wedgeFinLM D b c)).domDomCongr (finCongr (Nat.add_assoc p q r).symm) := by
  have hh := congrArg (fun t : (Fin (p+q+r) → E) →ₘₗ[R] V ↦ t.alternatization)
    (rawFin_assoc B C D L h a.toMultilinearMap b.toMultilinearMap c.toMultilinearMap)
  simp only [alternatization_rawFin,ExteriorAlternation.alternatization_domEquiv,
    AlternatingMap.coe_alternatization,Fintype.card_fin,map_nsmul,LinearMap.smul_apply,
    smul_smul,Nat.mul_assoc] at hh
  ext v
  apply (AddCommute.all _ _).eq_of_nsmul_eq_nsmul
    (Nat.mul_ne_zero (Nat.factorial_ne_zero r)
      (Nat.mul_ne_zero (Nat.factorial_ne_zero q) (Nat.factorial_ne_zero p)))
  simpa only [smul_apply,AlternatingMap.domDomCongr_apply] using congrArg (fun t ↦ t v) hh

end ANNS.ExteriorProduct
