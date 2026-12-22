module

public import ANNSUedaBridge.FormalTowerRing

/-! # ANNS IV.2.14. Quotients lowering the order of a jet -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

open Tower
variable {A : Type} [CommRing A] (I : Ideal A) {i j : ℕ}

theorem lower_onto (e : i ≤ j) : Surjective (lower I e) := by
  intro s
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective s
  exact ⟨take I j u,rfl⟩

theorem lower_kernel (e : i ≤ j) :
    RingHom.ker (lower I e) = (I ^ (i+1)).map (take I j) := by
  apply le_antisymm
  · intro s hs
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective s
    exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp
      (show take I i u = 0 from hs))
  · rw [Ideal.map_le_iff_le_comap]
    intro u hu
    exact (show take I i u = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hu)

theorem lower_power (e : i ≤ j) :
    RingHom.ker (lower I e) = RingHom.ker (lower I (Nat.zero_le j)) ^ (i+1) := by
  rw [lower_kernel I e,lower_kernel I (Nat.zero_le j),Nat.zero_add,pow_one,Ideal.map_pow]

end ANNS.ChapterIV.SteinLimit
