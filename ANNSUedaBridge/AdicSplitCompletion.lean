module

public import ANNSUedaBridge.AdicSplitOrder

/-! # ANNS IV.2.20. The completed ring of a split parameter, with all finite projections -/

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
open FormalPrinciple.Change.Tower

theorem polynomial_part (n : ℕ) (b : PowerSeries S) :
    ∃ a, X ^ n ∣ P.expansionMap a - b := by
  induction n generalizing b with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    have h : X ∣ b - C (constantCoeff b) := by
      rw [X_dvd_iff,map_sub,constantCoeff_C,sub_self]
    obtain ⟨q,hq⟩ := h
    obtain ⟨a,ha⟩ := ih q
    refine ⟨P.lift (constantCoeff b) + P.w * a,?_⟩
    rw [map_add,P.map_lift,P.map_times,pow_succ']
    convert mul_dvd_mul_left X ha using 1
    rw [mul_sub,← hq]
    ring

theorem dense : DenseMap P.ideal (axis S) P.expansionMap where
  orders := P.orders
  approx n b := by
    obtain ⟨a,h⟩ := P.polynomial_part n b
    exact ⟨a,by rwa [axis,Ideal.span_singleton_pow,Ideal.mem_span_singleton]⟩

def completion : Limit P.ideal ≃+* PowerSeries S :=
  P.dense.completion

theorem preserves (a : A) : P.completion (of P.ideal a) = P.expansionMap a :=
  P.dense.completion_of a

theorem level_formula (x : Limit P.ideal) (n : ℕ) :
    take (axis S) n (P.completion x) = P.dense.jetEquiv n (level _ n x) :=
  P.dense.finite x n

end SplitParameter
end
end ANNS.ChapterIV.JetTopology
