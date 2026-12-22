module

public import ANNSUedaBridge.FormalModuleInduced

/-! # ANNS IV.2.19. Assembling a sequence from consecutive congruences -/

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

theorem coherent_reps {s : ℕ → M}
    (e : ∀ i, s (i+1) - s i ∈ part I M i) (d : m ≤ n) :
    reduce I M m (s n) = reduce I M m (s m) := by
  induction n, d using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    apply Eq.trans _ ih
    exact eq_reduce.mpr ((Submodule.smul_mono_left
      (Ideal.pow_le_pow_right (Nat.succ_le_succ hn))) (e n))

/-- A family coherent at successive positive powers determines precisely
one element of the adic completion. -/
theorem assemble (I : Ideal A) (s : ℕ → M)
    (e : ∀ i, s (i+1) - s i ∈ part I M i) :
    ∃! z : AdicCompletion I M, ∀ i, trunc I M i z = reduce I M i (s i) := by
  have h : AdicCompletion.IsAdicCauchy I M s := by
    intro i j d
    rw [SModEq.sub_mem]
    have a := eq_reduce.mp (coherent_reps e d).symm
    exact (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ i))) a
  have u (i : ℕ) :
      trunc I M i (AdicCompletion.mk I M ⟨s,h⟩) = reduce I M i (s i) := by
    change reduce I M i (s (i+1)) = _
    exact coherent_reps e (Nat.le_succ i)
  exact ⟨_,u,fun _ t => ext fun n => (t n).trans (u n).symm⟩

end FormalPrinciple.Change.ModuleTower
end
end ANNS.ChapterIV.JetTopology
