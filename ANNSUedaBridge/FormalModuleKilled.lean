module

public import ANNSUedaBridge.FormalModuleAssemble

/-! # ANNS IV.2.19. A single sufficiently high level detects vectors annihilated by an ideal power -/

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

theorem part_eq_bot (hf : M →ₗ[A] N) (u : Surjective hf)
    (k : ∀ x ∈ part I M n, hf x = 0) : part I N n = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨x,t,rfl⟩ := part_lift I hf u hy
  exact k x t

theorem reduce_injective (h : part I M n = ⊥) : Injective (reduce I M n) := by
  intro a b e
  rw [eq_reduce,h,Submodule.mem_bot,sub_eq_zero] at e
  exact e

theorem truncate_injective (h : part I M n = ⊥) : Injective (trunc I M n) := by
  intro z w e
  apply ext
  intro k
  obtain ⟨a,u⟩ := exists_rep z (max n k)
  obtain ⟨b,v⟩ := exists_rep w (max n k)
  have eq := reduce_injective h ((lower u (le_max_left _ _)).symm.trans
    (e.trans (lower v (le_max_left _ _))))
  rw [lower u (le_max_right n k),lower v (le_max_right n k),eq]

theorem complete_bijective (h : part I M n = ⊥) :
    Bijective (AdicCompletion.of I M) := by
  refine ⟨fun a b e => reduce_injective h (congrArg (trunc I M n) e),fun z => ?_⟩
  obtain ⟨x,e⟩ := exists_rep z n
  exact ⟨x,truncate_injective h e.symm⟩

theorem collapse (h : part I M n = ⊥) {s : AdicCompletion I M} {x : M}
    (e : trunc I M n s = reduce I M n x) : s = AdicCompletion.of I M x :=
  truncate_injective h e

theorem quotient_map_eq (f : M →ₗ[A] N) (u : Surjective f)
    (k : ∀ x, f x = 0 ↔ x ∈ part I M n) (z w : AdicCompletion I M) :
    AdicCompletion.map I f z = AdicCompletion.map I f w ↔ trunc I M n z = trunc I M n w := by
  have d := part_eq_bot f u fun x => (k x).mpr
  obtain ⟨x,a⟩ := exists_rep z n
  obtain ⟨y,b⟩ := exists_rep w n
  rw [collapse d (map_rep f a),collapse d (map_rep f b),
    (complete_bijective d).1.eq_iff,a,b,eq_reduce,← sub_eq_zero,← map_sub,k]

theorem quotient_map_zero (f : M →ₗ[A] N) (u : Surjective f)
    (k : ∀ x, f x = 0 ↔ x ∈ part I M n) (z : AdicCompletion I M) :
    AdicCompletion.map I f z = 0 ↔ trunc I M n z = 0 := by
  simpa only [map_zero] using quotient_map_eq f u k z 0

end FormalPrinciple.Change.ModuleTower
end
end ANNS.ChapterIV.JetTopology
