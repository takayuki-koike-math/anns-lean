module

public import ANNSUedaBridge.FormalTowerEquiv
public import Mathlib.RingTheory.AdicCompletion.Completeness

/-! # ANNS IV.2.22–24. The concrete tower agrees with an adically complete base ring. -/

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
variable {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {D : Ideal B}
    {n m : ℕ}

theorem top_power (I : Ideal A) (n : ℕ) :
    (I ^ n • ⊤ : Submodule A A) = I ^ n :=
  Ideal.mul_top _

theorem separated (I : Ideal A) [IsHausdorff I A] : Injective (of I) := by
  intro x y e
  apply sub_eq_zero.mp
  apply IsHausdorff.haus' (I:=I)
  intro n
  rw [SModEq.sub_mem,sub_zero,top_power]
  have t : take I n x = take I n y := congrArg (level I n) e
  exact Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.Quotient.eq.mp t)

theorem complete (I : Ideal A) [IsPrecomplete I A] : Surjective (of I) := by
  intro t
  choose a ha using fun n => Ideal.Quotient.mk_surjective (level I n t)
  have b {m n : ℕ} (h : m ≤ n) : take I m (a n) = level I m t :=
    (congrArg (lower I h) (ha n)).trans (compat t h)
  have c {m n : ℕ} (h : m ≤ n) : a m - a n ∈ I ^ m :=
    Ideal.pow_le_pow_right (Nat.le_succ m) (Ideal.Quotient.eq.mp ((ha m).trans (b h).symm))
  obtain ⟨x,hx⟩ := IsPrecomplete.prec' (I:=I) a (by
    intro m n h
    rw [SModEq.sub_mem,top_power]
    exact c h)
  refine ⟨x,ext ?_⟩
  intro m
  have e := hx (m+1)
  rw [SModEq.sub_mem,top_power] at e
  exact (Ideal.Quotient.eq.mpr e).symm.trans (b (Nat.le_succ m))

def ofEquiv (I : Ideal A) [IsAdicComplete I A] : A ≃+* Limit I :=
  RingEquiv.ofBijective (of I) ⟨separated I,complete I⟩

end FormalPrinciple.Change.Tower
end
end ANNS.ChapterIV.JetTopology
