module

public import Oka.FlatnessTensor

/-! A free presentation with injective reduction modulo the maximal ideal preserves injectivity for all inclusions with finite length cokernel. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Flatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing RingTheory.Sequence
variable {R : Type} [CommRing R] {M N F K : Type}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup F] [Module R F] [AddCommGroup K] [Module R K]

open scoped TensorProduct


variable [IsLocalRing R] [Module.Flat R F]
variable (i : K →ₗ[R] F) (π : F →ₗ[R] M)
variable (hπ : Function.Surjective π) (e : Function.Exact i π)
variable (h : Function.Injective (i.lTensor (R ⧸ maximalIdeal R)))

include hπ e h in
theorem injective [IsNoetherianRing R] (J : Ideal R) {n : ℕ}
    (t : maximalIdeal R ^ n ≤ J) :
    Function.Injective (J.subtype.lTensor M) :=
  lTensor_injective_of_exact_of_exact_of_rTensor_injective e hπ
    (LinearMap.exact_subtype_mkQ J) J.mkQ_surjective
    ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).mp
      (finite_length i h (quotient_length J t)))
    (Module.Flat.lTensor_preserves_injective_linearMap _ J.subtype_injective)

theorem injective_of_flat_presentation [IsNoetherianRing R] (p : F →ₗ[R] M)
    (hp : Function.Surjective p) {l : List R}
    (w : IsWeaklyRegular M l) (s : Ideal.ofList l = maximalIdeal R)
    (J : Ideal R) {n : ℕ} (t : maximalIdeal R ^ n ≤ J) :
    Function.Injective (J.subtype.lTensor M) := by
  have z := LinearMap.exact_subtype_ker_map p
  have g := RegularSequence.residue_injective p.ker.subtype p.ker.subtype_injective p hp z w
  rw [s] at g
  exact injective p.ker.subtype p hp z g J t

omit [Module.Flat R F] in
theorem injective_of_weak [IsNoetherianRing R] {l : List R}
    (w : IsWeaklyRegular M l) (s : Ideal.ofList l = maximalIdeal R)
    (J : Ideal R) {n : ℕ} (t : maximalIdeal R ^ n ≤ J) :
    Function.Injective (J.subtype.lTensor M) := by
  let p := Finsupp.linearCombination R (id : M → M)
  have hp : Function.Surjective p := fun x =>
    ⟨Finsupp.single x 1,by simp [p]⟩
  exact injective_of_flat_presentation p hp w s J t
end Oka.Grauert.Flatness
