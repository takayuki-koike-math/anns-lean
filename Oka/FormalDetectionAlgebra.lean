module

public import Oka.FormalFrameDescent

/-! Adic completion at any proper ideal reflects injectivity, surjectivity and bijectivity for finite local modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalDetection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {K H L : Type} [CommRing K] 
variable [AddCommGroup H] [Module K H] [AddCommGroup L] [Module K L]
variable [IsLocalRing K] [Module.Finite K L]
variable (J : Ideal K) (hj : J ≠ ⊤) (v : H →ₗ[K] L)

include hj

theorem surjective : Function.Surjective (AdicCompletion.map J v) ↔ Function.Surjective v := by
  refine ⟨fun h => ?_,AdicCompletion.map_surjective J⟩
  apply LinearMap.range_eq_top.mp
  apply top_unique
  have jac : J ≤ Ring.jacobson K :=
    (IsLocalRing.le_maximalIdeal hj).trans
      ((IsLocalRing.maximalIdeal_le_jacobson ⊥).trans Ideal.jacobson_bot.le)
  apply Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top jac
  intro y _
  obtain ⟨x,hx⟩ := h (AdicCompletion.of J L y)
  obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective _ (x.val 1)
  have e := congrArg (fun t : AdicCompletion J L => t.val 1) hx
  rw [AdicCompletion.map_val_apply,← hz,LinearMap.reduceModIdeal_apply,AdicCompletion.of_apply] at e
  have g : y - v z ∈ (J ^ 1 • ⊤ : Submodule K L) :=
    Submodule.Quotient.eq _ |>.mp e.symm
  rw [pow_one] at g
  exact Submodule.mem_sup.mpr ⟨v z,⟨z,rfl⟩,_,g,add_sub_cancel _ _⟩

variable [IsNoetherianRing K] [Module.Finite K H]

omit [Module.Finite K L] in
theorem separated : Function.Injective (AdicCompletion.of J H) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  change x ∈ (⊥ : Submodule K H)
  rw [← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing J hj,Submodule.mem_iInf]
  intro n
  exact (Submodule.Quotient.mk_eq_zero _).mp
    (congrArg (fun t : AdicCompletion J H => t.val n) hx)

theorem injective : Function.Injective (AdicCompletion.map J v) ↔ Function.Injective v := by
  refine ⟨fun h x y e => separated J hj (h ?_),AdicCompletion.map_injective J⟩
  rw [AdicCompletion.map_of,AdicCompletion.map_of,e]

theorem bijective : Function.Bijective (AdicCompletion.map J v) ↔ Function.Bijective v :=
  and_congr (injective J hj v) (surjective J hj v)
end Oka.Grauert.FormalDetection
