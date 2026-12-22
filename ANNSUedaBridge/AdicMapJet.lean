module

public import ANNSUedaBridge.AdicRingTower

/-! # ANNS IV.2.22–24. Maps preserving orders and approximating every finite jet -/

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
variable {A B : Type} [CommRing A] [CommRing B]
    {I : Ideal A} {D : Ideal B} {g : A →+* B} {n m : ℕ}

structure DenseMap (I : Ideal A) (D : Ideal B) (g : A →+* B) : Prop where
  orders : ∀ n a, a ∈ I ^ n ↔ g a ∈ D ^ n
  approx : ∀ n b, ∃ a, g a - b ∈ D ^ n

namespace DenseMap
variable (e : DenseMap I D g)
include e

def jet (n : ℕ) : Jet I n →+* Jet D n :=
  Ideal.Quotient.lift _ ((take D n).comp g) fun a h =>
    Ideal.Quotient.eq_zero_iff_mem.mpr ((e.orders _ a).mp h)

theorem jet_take (n : ℕ) (a : A) : e.jet n (take I n a) = take D n (g a) := rfl

theorem commutes (h : m ≤ n) (a : Jet I n) :
    lower D h (e.jet n a) = e.jet m (lower I h a) := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  rfl

theorem jet_injective (n : ℕ) : Injective (e.jet n) := by
  intro a b h
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
  apply Ideal.Quotient.eq.mpr
  rw [e.orders,map_sub]
  exact Ideal.Quotient.eq.mp (show take D n (g x) = take D n (g y) from h)

theorem jet_surjective (n : ℕ) : Surjective (e.jet n) := by
  intro b
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨x,h⟩ := e.approx (n+1) y
  exact ⟨take I n x, (e.jet_take n x).trans (Ideal.Quotient.eq.mpr h)⟩

def jetEquiv (n : ℕ) : Jet I n ≃+* Jet D n :=
  RingEquiv.ofBijective (e.jet n) ⟨e.jet_injective n,e.jet_surjective n⟩

end DenseMap
end FormalPrinciple.Change.Tower
end
end ANNS.ChapterIV.JetTopology
