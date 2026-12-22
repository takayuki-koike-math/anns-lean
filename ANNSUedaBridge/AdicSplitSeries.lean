module

public import ANNSUedaBridge.AdicSplitParameter

/-! # ANNS IV.2.20. Extraction of the successive Taylor coefficients by division -/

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

def encode (a : A) : PowerSeries S := PowerSeries.mk (fun n => P.base ((P.div^[n]) a))

theorem coefficients (a : A) (n : ℕ) :
    coeff n (P.encode a) = P.base ((P.div^[n]) a) := coeff_mk _ _

theorem start (a : A) : coeff 0 (P.encode a) = P.base a := by
  rw [P.coefficients,iterate_zero_apply]

theorem next_coeff (a : A) (n : ℕ) :
    coeff (n+1) (P.encode a) = coeff n (P.encode (P.div a)) := by
  rw [P.coefficients,P.coefficients,iterate_succ_apply]

theorem step (a : A) : P.encode a = C (P.base a) + X * P.encode (P.div a) := by
  apply PowerSeries.ext
  rintro (_|n)
  · rw [P.start,map_add,coeff_zero_C,coeff_zero_X_mul,add_zero]
  rw [P.next_coeff,map_add,coeff_succ_C,zero_add,coeff_succ_X_mul]

theorem encode_add (a b : A) : P.encode (a+b) = P.encode a + P.encode b := by
  apply PowerSeries.ext
  intro n
  rw [map_add]
  induction n generalizing a b with
  | zero => rw [P.start,P.start,P.start,map_add]
  | succ n ih => rw [P.next_coeff,P.next_coeff,P.next_coeff,P.div_add,ih]

theorem encode_smul (s : S) (a : A) :
    P.encode (P.lift s * a) = C s * P.encode a := by
  apply PowerSeries.ext
  intro n
  rw [coeff_C_mul]
  induction n generalizing a with
  | zero => rw [P.start,P.start,map_mul,P.split]
  | succ n ih => rw [P.next_coeff,P.next_coeff,P.div_smul,ih]

theorem encode_zero : P.encode 0 = 0 := by
  have e := P.encode_add 0 0
  rw [add_zero,eq_comm,add_eq_left] at e
  exact e

theorem encode_lift (s : S) : P.encode (P.lift s) = C s := by
  rw [P.step,P.div_lift,P.split,P.encode_zero,mul_zero,add_zero]

end SplitParameter
end
end ANNS.ChapterIV.JetTopology
