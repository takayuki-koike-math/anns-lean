module

public import ANNSUedaBridge.FormalAdicTower
public import Mathlib.RingTheory.AdicCompletion.Functoriality

/-! # ANNS IV.2.19. Finite representatives of completed vectors and the scalar action -/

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
namespace FormalPrinciple.Change.ModuleTower
open Tower
variable {A : Type} [CommRing A] {I : Ideal A} {m n : ℕ}
    {M N P : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup P] [Module A P]

/-- Level n has exponent n+1 throughout, as in IV.2.17. -/
abbrev part (I : Ideal A) (M : Type) [AddCommGroup M] [Module A M] (n : ℕ) :=
  (I ^ (n+1) • ⊤ : Submodule A M)

abbrev trunc (I : Ideal A) (M : Type) [AddCommGroup M] [Module A M] (n : ℕ) :=
  AdicCompletion.eval I M (n+1)

abbrev reduce (I : Ideal A) (M : Type) [AddCommGroup M] [Module A M] (n : ℕ) :=
  (part I M n).mkQ

theorem lower {z : AdicCompletion I M} {x : M}
    (h : trunc I M n z = reduce I M n x) (d : m ≤ n) :
    trunc I M m z = reduce I M m x := by
  have t := congrArg (AdicCompletion.transitionMap I M (Nat.succ_le_succ d)) h
  exact (z.property (Nat.succ_le_succ d)).symm.trans t

theorem exists_rep (z : AdicCompletion I M) (n : ℕ) :
    ∃ x : M, trunc I M n z = reduce I M n x := by
  obtain ⟨x,e⟩ := Submodule.mkQ_surjective (part I M n) (trunc I M n z)
  exact ⟨x,e.symm⟩

theorem ext {z w : AdicCompletion I M}
    (h : ∀ n : ℕ, trunc I M n z = trunc I M n w) : z = w := by
  apply AdicCompletion.ext
  intro n
  cases n with
  | zero =>
    rw [show z.val 0 = AdicCompletion.eval I M 0 z from rfl,
        show w.val 0 = AdicCompletion.eval I M 0 w from rfl]
    obtain ⟨x,e⟩ := exists_rep z 0
    obtain ⟨y,g⟩ := exists_rep w 0
    have a := congrArg (AdicCompletion.transitionMap I M (Nat.zero_le 1)) e
    have b := congrArg (AdicCompletion.transitionMap I M (Nat.zero_le 1)) g
    refine ((z.property _).symm.trans a).trans (Eq.trans ?_ ((w.property _).symm.trans b).symm)
    change Submodule.Quotient.mk (p := (I ^ 0 • ⊤ : Submodule A M)) x =
      Submodule.Quotient.mk y
    rw [Submodule.Quotient.eq]
    simp [Ideal.one_eq_top]
  | succ n => exact h n

theorem act_rep {c : Limit I} {a : A} {z : AdicCompletion I M} {x : M}
    (ha : level I n c = Tower.take I n a) (hz : trunc I M n z = reduce I M n x) :
    trunc I M n ((identify I).symm c • z) = reduce I M n (a • x) := by
  have e : AdicCompletion.evalₐ I (n+1) ((identify I).symm c) =
      Ideal.Quotient.mk _ a := by
    change level I n ((identify I) ((identify I).symm c)) = Tower.take I n a
    rw [RingEquiv.apply_symm_apply,ha]
  rw [AdicCompletion.eval_apply,AdicCompletion.smul_eval,AdicCompletion.val_smul_eq_evalₐ_smul,e]
  change _ • trunc I M n z = _
  rw [hz]
  rfl

theorem map_rep (f : M →ₗ[A] N) {z : AdicCompletion I M} {x : M}
    (hz : trunc I M n z = reduce I M n x) :
    trunc I N n (AdicCompletion.map I f z) = reduce I N n (f x) := by
  rw [AdicCompletion.eval_apply, AdicCompletion.map_val_apply]
  exact congrArg (f.reduceModIdeal (I ^ (n+1))) hz

end FormalPrinciple.Change.ModuleTower
end
end ANNS.ChapterIV.JetTopology
