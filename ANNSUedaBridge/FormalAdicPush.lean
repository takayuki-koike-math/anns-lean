module

public import ANNSUedaBridge.AdicRingTower

/-! # ANNS IV.2.18. Functoriality of jet towers for a homomorphism carrying one ideal into another -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalPrinciple.Change.Tower

variable {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {D : Ideal B} {n m : ℕ}

variable {g : A →+* B}

theorem push_mem (u : I ≤ D.comap g) {a : A} (ha : a ∈ I ^ n) : g a ∈ D ^ n :=
  Ideal.le_comap_pow g n (Ideal.pow_right_mono u n ha)

def pushJet (u : I ≤ D.comap g) (n : ℕ) : Jet I n →+* Jet D n :=
  Ideal.Quotient.lift _ ((take D n).comp g) fun _ ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (push_mem u ha)

theorem push_take (u : I ≤ D.comap g) (n : ℕ) (a : A) :
    pushJet u n (take I n a) = take D n (g a) := rfl

theorem push_compat (u : I ≤ D.comap g) (h : m ≤ n) (a : Jet I n) :
    lower D h (pushJet u n a) = pushJet u m (lower I h a) := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  rfl

def pushLimit (u : I ≤ D.comap g) : Limit I →+* Limit D where
  toFun s := ⟨fun n => pushJet u n (level I n s), fun _ m h =>
    (push_compat u h _).trans (congrArg (pushJet u m) (compat s h))⟩
  map_zero' := ext fun n => map_zero (pushJet u n)
  map_one' := ext fun n => map_one (pushJet u n)
  map_add' s t := ext fun n => map_add (pushJet u n) (level I n s) (level I n t)
  map_mul' s t := ext fun n => map_mul (pushJet u n) (level I n s) (level I n t)

theorem push_level (u : I ≤ D.comap g) (n : ℕ) (s : Limit I) :
    level D n (pushLimit u s) = pushJet u n (level I n s) := rfl

theorem push_of (u : I ≤ D.comap g) (x : A) :
    pushLimit u (of I x) = of D (g x) :=
  ext fun n => push_take u n x

end FormalPrinciple.Change.Tower
end
end ANNS.ChapterIV.JetTopology
