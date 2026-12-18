module

public import Oka.MatrixCutTensor

/-! A kernel with flat target is pure. This applies to arbitrary quotients, including singular residue fields. -/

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

variable (i : L →ₗ[R] M) (p : M →ₗ[R] N)
variable (hi : Function.Injective i) (hp : Function.Surjective p) (e : Function.Exact i p)
include hi hp e

theorem pure_of_presentation [Module.Flat R N] {A F : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup F] [Module R F] [Module.Flat R F] (q : F →ₗ[R] A)
    (s : Function.Surjective q) : Function.Injective (i.lTensor A) :=
  lTensor_injective_of_exact_of_exact_of_rTensor_injective
    (LinearMap.exact_subtype_ker_map q) s e hp
    (Module.Flat.rTensor_preserves_injective_linearMap q.ker.subtype q.ker.subtype_injective)
    (Module.Flat.lTensor_preserves_injective_linearMap i hi)

theorem pure_of_flat [Module.Flat R N] (A : Type) [AddCommGroup A] [Module R A] :
    Function.Injective (i.lTensor A) := by
  let f := Finsupp.linearCombination R (id : A → A)
  have hf : Function.Surjective f := fun x => ⟨Finsupp.single x 1,by simp [f]⟩
  exact pure_of_presentation i p hi hp e f hf

theorem flat_of_kernel [Module.Flat R M] [Module.Flat R N] : Module.Flat R L := by
  rw [Module.Flat.iff_lTensor_injective]
  intro J _
  have h : Function.Injective (i.rTensor J) :=
    (LinearMap.lTensor_inj_iff_rTensor_inj _ _).mp (pure_of_flat i p hi hp e J)
  have j := Module.Flat.lTensor_preserves_injective_linearMap (M := M) _ J.subtype_injective
  have a : Function.Injective ((i.rTensor R).comp (J.subtype.lTensor L)) := by
    rw [LinearMap.rTensor_comp_lTensor,← LinearMap.lTensor_comp_rTensor]
    exact j.comp h
  exact fun _ _ t => a (congrArg (i.rTensor R) t)
end Oka.Grauert.Perfect
