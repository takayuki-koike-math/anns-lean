module

public import ANNSUedaBridge.AdicRingTower

/-! # ANNS IV.2.18. Comparing the jet tower and mathlib adic completion, with the shift by one -/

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

theorem eval_compatible (t : AdicCompletion I A) (d : m ≤ n) :
    lower I d (AdicCompletion.evalₐ I (n+1) t) = AdicCompletion.evalₐ I (m+1) t := by
  obtain ⟨s,rfl⟩ := AdicCompletion.mk_surjective I A t
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
  have e := s.property (Nat.succ_le_succ d)
  rw [SModEq.sub_mem, top_power] at e
  exact Ideal.Quotient.eq.mpr (by simpa [neg_sub] using (I ^ (m+1)).neg_mem e)

def fromCompletion (I : Ideal A) : AdicCompletion I A →+* Limit I where
  toFun t := ⟨fun n => AdicCompletion.evalₐ I (n+1) t, fun _ _ h => eval_compatible t h⟩
  map_zero' := ext fun _ => map_zero (AdicCompletion.evalₐ I _)
  map_one' := ext fun _ => map_one (AdicCompletion.evalₐ I _)
  map_add' _ _ := ext fun _ => map_add (AdicCompletion.evalₐ I _) _ _
  map_mul' _ _ := ext fun _ => map_mul (AdicCompletion.evalₐ I _) _ _

theorem at_completion (t : AdicCompletion I A) (n : ℕ) :
    level I n (fromCompletion I t) = AdicCompletion.evalₐ I (n+1) t := rfl

theorem fromCompletion_of (I : Ideal A) (a : A) :
    fromCompletion I (algebraMap A (AdicCompletion I A) a) = of I a :=
  ext fun n => AdicCompletion.evalₐ_of I (n+1) a

theorem representative (t : Limit I) :
    ∃ s : ℕ → A, ∀ n, take I n (s n) = level I n t := by
  choose s hs using fun n => Ideal.Quotient.mk_surjective (level I n t)
  exact ⟨s,hs⟩

theorem representative_compatible {s : ℕ → A} {t : Limit I}
    (hs : ∀ n, take I n (s n) = level I n t) (d : m ≤ n) :
    take I m (s n) = level I m t :=
  (congrArg (lower I d) (hs n)).trans (compat t d)

theorem fromCompletion_surjective (I : Ideal A) : Surjective (fromCompletion I) := by
  intro t
  obtain ⟨s,hs⟩ := representative t
  have c : AdicCompletion.IsAdicCauchy I A s := by
    intro m n d
    rw [SModEq.sub_mem, top_power]
    exact Ideal.pow_le_pow_right (Nat.le_succ m)
      (Ideal.Quotient.eq.mp ((hs m).trans (representative_compatible hs d).symm))
  refine ⟨AdicCompletion.mk I A ⟨s,c⟩, ext ?_⟩
  intro n
  rw [at_completion, AdicCompletion.evalₐ_mk]
  exact representative_compatible hs (Nat.le_succ n)

theorem fromCompletion_injective (I : Ideal A) : Injective (fromCompletion I) := by
  intro a b h
  apply AdicCompletion.ext_evalₐ
  intro n
  cases n with
  | zero =>
    obtain ⟨u,e⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I 0 a)
    obtain ⟨v,t⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I 0 b)
    rw [← e, ← t, Ideal.Quotient.eq]
    simp [Ideal.one_eq_top]
  | succ n => exact congrArg (level I n) h

def identify (I : Ideal A) : AdicCompletion I A ≃+* Limit I :=
  RingEquiv.ofBijective (fromCompletion I) ⟨fromCompletion_injective I, fromCompletion_surjective I⟩

end FormalPrinciple.Change.Tower
end
end ANNS.ChapterIV.JetTopology
