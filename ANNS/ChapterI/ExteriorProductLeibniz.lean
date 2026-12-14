module

public import ANNS.ChapterI.ExteriorProductFin

/-! # The graded Leibniz rule for alternating a bilinear product

Both factors may have arbitrary degree. The factorials are cancelled in a
torsion-free coefficient group; the right-hand sign is the sign of an actual
cycle moving the derivative past the p left slots.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Function Equiv

namespace ANNS.ExteriorProduct
open ExteriorAlternation AlternatingMap

variable {R E F G H : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    [IsAddTorsionFree H] {p q : ℕ}

theorem alternation_wedge_left (B : F →ₗ[R] G →ₗ[R] H)
    (f : E →ₗ[R] E [⋀^Fin p]→ₗ[R] F) (b : E [⋀^Fin q]→ₗ[R] G) :
    alternatizeUncurryFin (((wedgeFinLM B).flip b).comp f)=
      (wedge B (alternatizeUncurryFin f) b).domDomCongr (leftSumEquiv p q) := by
  let T := ((rawFinLM B).flip b.toMultilinearMap).comp (toMultilinearMapLM.comp f)
  have hT : (alternatizationLM (Fin (p+q))).comp T=
      (p.factorial*q.factorial) • (((wedgeFinLM B).flip b).comp f) := by
    ext u v
    exact congrArg (fun a ↦ a v) (alternatization_rawFin_alternating B (f u) b)
  have ha := alternatizeUncurryFin_alternatization T
  rw [hT,alternatizeUncurryFin_smul] at ha
  change (p.factorial*q.factorial) • alternatizeUncurryFin (((wedgeFinLM B).flip b).comp f)=
    (((rawFinLM B).flip b.toMultilinearMap).comp (toMultilinearMapLM.comp f)).uncurryLeft.alternatization at ha
  rw [uncurry_rawFin_left,alternatization_domEquiv,alternatization_raw,
    alternatization_uncurryLeft,coe_alternatization,wedge_nsmul_left,wedge_nsmul_right] at ha
  ext v
  apply (AddCommute.all _ _).eq_of_nsmul_eq_nsmul
    (Nat.mul_ne_zero (Nat.factorial_ne_zero p) (Nat.factorial_ne_zero q))
  simpa only [smul_apply,domDomCongr_apply,Fintype.card_fin,smul_smul] using
    congrArg (fun a ↦ a v) ha

theorem alternation_wedge_right (B : F →ₗ[R] G →ₗ[R] H)
    (a : E [⋀^Fin p]→ₗ[R] F) (g : E →ₗ[R] E [⋀^Fin q]→ₗ[R] G) :
    alternatizeUncurryFin ((wedgeFinLM B a).comp g)=
      ((-1 : ℤ)^p) • (wedge B a (alternatizeUncurryFin g)).domDomCongr (rightSumEquiv p q) := by
  let T := (rawFinLM B a.toMultilinearMap).comp (toMultilinearMapLM.comp g)
  have hT : (alternatizationLM (Fin (p+q))).comp T=
      (p.factorial*q.factorial) • ((wedgeFinLM B a).comp g) := by
    ext u v
    exact congrArg (fun b ↦ b v) (alternatization_rawFin_alternating B a (g u))
  have ha := alternatizeUncurryFin_alternatization T
  rw [hT,alternatizeUncurryFin_smul] at ha
  change (p.factorial*q.factorial) • alternatizeUncurryFin ((wedgeFinLM B a).comp g)=
    ((rawFinLM B a.toMultilinearMap).comp (toMultilinearMapLM.comp g)).uncurryLeft.alternatization at ha
  rw [uncurry_rawFin_right,alternatization_domPerm,moveDerivative_sign,
    alternatization_domEquiv,alternatization_raw,coe_alternatization,
    alternatization_uncurryLeft,wedge_nsmul_left,wedge_nsmul_right] at ha
  ext v
  apply (AddCommute.all _ _).eq_of_nsmul_eq_nsmul
    (Nat.mul_ne_zero (Nat.factorial_ne_zero p) (Nat.factorial_ne_zero q))
  simpa only [smul_apply,domDomCongr_apply,Fintype.card_fin,smul_smul,
    Units.smul_def,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,
    smul_comm ((-1 : ℤ)^p)] using congrArg (fun a ↦ a v) ha

end ANNS.ExteriorProduct
