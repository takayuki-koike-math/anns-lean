module

public import ANNSUedaBridge.AdicRingTower

/-! # ANNS IV.2.22–24. The intrinsic nilpotence bound for quotients by powers of a prime -/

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
namespace FormalPrinciple.Change.Tower
variable {A : Type} [CommRing A] (P : Ideal A)

theorem nilpotent_power (hP : P.IsPrime) (n : ℕ) (z : Jet P n) :
    IsNilpotent z ↔ z ^ (n+1) = 0 := by
  refine ⟨?_,fun h => ⟨n+1,h⟩⟩
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  rintro ⟨i,hi⟩
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem] at hi ⊢
  have t : P ^ (n+1) ≤ P := Ideal.pow_le_self (by omega)
  exact Ideal.pow_mem_pow (hP.mem_of_pow_mem i (t hi)) _

theorem no_equiv (hP : P.IsPrime) {m n : ℕ} (z : Jet P m)
    (hz : IsNilpotent z) (h : z ^ (n+1) ≠ 0) :
    ¬ Nonempty (Jet P m ≃+* Jet P n) := by
  rintro ⟨e⟩
  apply h
  apply e.injective
  rw [map_zero,map_pow]
  apply (nilpotent_power P hP n _).mp
  obtain ⟨i,hi⟩ := hz
  exact ⟨i,by rw [← map_pow,hi,map_zero]⟩

end FormalPrinciple.Change.Tower
end
end ANNS.ChapterIV.JetTopology
