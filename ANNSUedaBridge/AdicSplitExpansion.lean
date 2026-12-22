module

public import ANNSUedaBridge.AdicSplitSeries

/-! # ANNS IV.2.20. A ring homomorphism to the power series with coefficients on the base -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open scoped Classical
namespace SplitParameter
variable {A S : Type} [CommRing A] [CommRing S] (P : SplitParameter A S)

open PowerSeries

theorem prod_step (a b : A) :
    P.encode a * P.encode b = C (P.base (a*b)) +
      X * (P.encode (P.div a) * P.encode b + C (P.base a) * P.encode (P.div b)) := by
  conv_lhs => lhs; rw [P.step]
  rw [add_mul,mul_assoc,map_mul,map_mul,mul_add X]
  conv_lhs => lhs; rhs; rw [P.step]
  ring

theorem encode_mul (a b : A) : P.encode (a*b) = P.encode a * P.encode b := by
  apply PowerSeries.ext
  intro n
  induction n generalizing a b with
  | zero =>
    rw [P.start,map_mul,coeff_zero_eq_constantCoeff_apply,map_mul,
      ← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply,P.start,P.start]
  | succ n ih =>
    rw [P.prod_step,map_add,coeff_succ_C,zero_add,coeff_succ_X_mul,P.next_coeff,P.div_mul,
      P.encode_add,P.encode_smul,map_add,map_add,ih]

def expansionMap : A →+* PowerSeries S where
  toFun := P.encode
  map_one' := by simpa only [map_one] using P.encode_lift 1
  map_zero' := P.encode_zero
  map_mul' := P.encode_mul
  map_add' := P.encode_add

theorem map_lift (s : S) : P.expansionMap (P.lift s) = C s := P.encode_lift s

theorem map_times (a : A) : P.expansionMap (P.w * a) = X * P.expansionMap a := by
  change P.encode _ = X * P.encode a
  rw [P.step,map_mul,P.vanishes,zero_mul,map_zero,zero_add,P.div_w]

theorem map_parameter : P.expansionMap P.w = X := by
  simpa only [mul_one,map_one] using P.map_times 1

theorem constant (a : A) : constantCoeff (P.expansionMap a) = P.base a := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact P.start a

end SplitParameter
end
end ANNS.ChapterIV.JetTopology
