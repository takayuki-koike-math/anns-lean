module

public import Oka.MatrixCutTensor

/-! Finite products of flat modules and scalar multiples in a product. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] {M N L : Type}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup L] [Module R L]

open scoped TensorProduct

theorem tensor_parts (z : (M × N) ⊗[R] L) :
    (LinearMap.inl R M N).rTensor L ((LinearMap.fst R M N).rTensor L z) +
      (LinearMap.inr R M N).rTensor L ((LinearMap.snd R M N).rTensor L z) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [LinearMap.rTensor_tmul,← TensorProduct.add_tmul]
    simp
  | add x y h k => simp only [map_add]; rw [add_add_add_comm,h,k]

theorem tensor_vanish {X : Type} [AddCommGroup X] [Module R X]
    [Module.Flat R N] (f : M →ₗ[R] N) (a : L →ₗ[R] X) (ha : Function.Injective a)
    {z : M ⊗[R] L} (hz : a.lTensor M z = 0) : f.rTensor L z = 0 := by
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := N) a ha
  rw [map_zero,← LinearMap.comp_apply,LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor,LinearMap.comp_apply,hz,map_zero]

theorem flat_product [Module.Flat R M] [Module.Flat R N] : Module.Flat R (M × N) := by
  rw [Module.Flat.iff_lTensor_injective]
  intro P _
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have e := tensor_parts z
  rw [tensor_vanish (LinearMap.fst R M N) _ P.subtype_injective hz,
    tensor_vanish (LinearMap.snd R M N) _ P.subtype_injective hz,
    map_zero,map_zero,zero_add] at e
  exact e.symm
variable {P : Ideal R}

theorem map_multiple (f : M →ₗ[R] N) {x : M} (h : x ∈ P • (⊤ : Submodule R M)) :
    f x ∈ P • (⊤ : Submodule R N) := by
  refine Submodule.smul_induction_on h ?_ ?_
  · intro r hr y _
    rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz

theorem join_multiple {x : M} {y : N} (hx : x ∈ P • (⊤ : Submodule R M))
    (hy : y ∈ P • (⊤ : Submodule R N)) :
    (x,y) ∈ P • (⊤ : Submodule R (M × N)) := by
  have e : (LinearMap.inl R M N) x + (LinearMap.inr R M N) y = (x,y) := by simp
  rw [← e]
  exact Submodule.add_mem _ (map_multiple _ hx) (map_multiple _ hy)

end Oka.Grauert.Perfect
