module

public import ANNSUedaBridge.AdicSplitExpansion

/-! # ANNS IV.2.20. Reflection of divisibility to arbitrary order -/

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

theorem divide (a : A) (e : P.base a = 0) : P.w * P.div a = a := by
  rw [P.equation,e,map_zero,sub_zero]

theorem reflect (n : ℕ) (a : A) (h : X ^ n ∣ P.expansionMap a) : P.w ^ n ∣ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have hh := X_pow_dvd_iff.mp h
    have b : P.base a = 0 := (P.start a).symm.trans (hh 0 (Nat.succ_pos _))
    have t : X ^ n ∣ P.expansionMap (P.div a) := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      exact (P.next_coeff a i).symm.trans (hh (i+1) (Nat.succ_lt_succ hi))
    rw [pow_succ',← P.divide a b]
    exact mul_dvd_mul_left _ (ih _ t)

abbrev ideal : Ideal A := Ideal.span {P.w}

abbrev axis (S : Type) [CommRing S] : Ideal (PowerSeries S) := Ideal.span {X}

theorem orders (n : ℕ) (a : A) :
    a ∈ P.ideal ^ n ↔ P.expansionMap a ∈ axis S ^ n := by
  rw [ideal,axis,Ideal.span_singleton_pow,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  refine ⟨fun h => ?_,P.reflect n a⟩
  have e := map_dvd P.expansionMap h
  rwa [map_pow,P.map_parameter] at e

end SplitParameter
end
end ANNS.ChapterIV.JetTopology
