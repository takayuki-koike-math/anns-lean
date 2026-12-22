module

public import ANNSUedaBridge.FormalAdicTower

/-! # ANNS IV.2.18. The finite projection kernel for a finitely generated ideal, without a Noetherian hypothesis -/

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

/-- Stacks 05GG, via the mathlib theorem on the evaluation map. -/
theorem completion_power (h : I.FG) (x : AdicCompletion I A) (n : ℕ) :
    x ∈ (I ^ n).map (algebraMap A (AdicCompletion I A)) ↔
      AdicCompletion.evalₐ I n x = 0 := by
  rw [← Submodule.restrictScalars_mem A, ← Ideal.smul_top_eq_map,
    AdicCompletion.pow_smul_top_eq_ker_eval h, LinearMap.mem_ker]
  constructor
  · intro e
    rw [← AdicCompletion.factor_eval_eq_evalₐ I x (top_power I n).le, e, map_zero]
  · intro e
    rw [← AdicCompletion.factor_evalₐ_eq_eval I x (top_power I n).ge, e, map_zero]

theorem kernel_level (h : I.FG) (n : ℕ) :
    RingHom.ker (level I n) = (I ^ (n+1)).map (of I) := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr ?_)
  · intro a ha
    obtain ⟨x,rfl⟩ := fromCompletion_surjective I a
    have t := (completion_power h x (n+1)).mpr ha
    have g := Ideal.mem_map_of_mem (fromCompletion I) t
    rw [Ideal.map_map, show (fromCompletion I).comp (algebraMap A (AdicCompletion I A)) =
      of I from RingHom.ext (fromCompletion_of I)] at g
    exact g
  · intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha

theorem kernel_power (h : I.FG) (n : ℕ) :
    RingHom.ker (level I n) = (I.map (of I))^(n+1) := by
  rw [kernel_level h, Ideal.map_pow]

end FormalPrinciple.Change.Tower
end
end ANNS.ChapterIV.JetTopology
