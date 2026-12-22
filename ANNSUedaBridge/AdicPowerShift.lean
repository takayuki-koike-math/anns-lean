module

public import ANNSUedaBridge.AdicMapLimit

/-! # ANNS IV.2.22–24. Passage from a power of any ideal to the original tower, keeping the index -/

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
variable {A : Type} [CommRing A] (I : Ideal A)

def index (k n : ℕ) := k * (n+1) + n

theorem index_succ (k n : ℕ) : index k n + 1 = (k+1) * (n+1) := by
  rw [index,Nat.succ_mul,Nat.add_assoc]

theorem stage_pow (k n : ℕ) : (I ^ (k+1)) ^ (n+1) = I ^ (index k n + 1) := by
  rw [index_succ,pow_mul]

theorem power_refines (k : ℕ) : Refines (I ^ (k+1)) I := fun n =>
  ⟨n,by rw [stage_pow];exact Ideal.pow_le_pow_right (Nat.succ_le_succ (Nat.le_add_left _ _))⟩

theorem refines_power (k : ℕ) : Refines I (I ^ (k+1)) := fun n =>
  ⟨index k n,(stage_pow I k n).ge⟩

def powerEquiv (k : ℕ) : Limit (I ^ (k+1)) ≃+* Limit I :=
  compare (power_refines I k) (refines_power I k)

theorem power_of (k : ℕ) (a : A) : powerEquiv I k (of (I ^ (k+1)) a) = of I a :=
  change_of (power_refines I k) a

def reindex (k n : ℕ) : Jet (I ^ (k+1)) n ≃+* Jet I (index k n) :=
  Ideal.quotEquivOfEq (stage_pow I k n)

theorem reindex_take (k n : ℕ) (a : A) :
    reindex I k n (take (I ^ (k+1)) n a) = take I (index k n) a := rfl

theorem power_level (k n : ℕ) (a : Limit (I ^ (k+1))) :
    level I (index k n) (powerEquiv I k a) =
      reindex I k n (level (I ^ (k+1)) n a) := by
  have t := project (power_refines I k) a (stage_pow I k n).le
  refine t.trans ?_
  obtain ⟨x,h⟩ := Ideal.Quotient.mk_surjective (level (I ^ (k+1)) n a)
  rw [← h]
  rfl

end FormalPrinciple.Change.Tower
end
end ANNS.ChapterIV.JetTopology
