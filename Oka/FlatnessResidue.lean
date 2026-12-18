module

public import Oka.FlatnessCriterion

/-! The single maximal-ideal test, also over singular and nonreduced bases. -/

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
variable (S : Type) [CommRing S] [Algebra R S] [Module S M] [IsScalarTower R S M]
variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]

open scoped TensorProduct


variable [IsNoetherianRing R]

theorem open_of_maximal [Module.Flat R F] (p : F →ₗ[R] M) (hp : Function.Surjective p)
    (h : Function.Injective ((maximalIdeal R).subtype.lTensor M))
    (J : Ideal R) {n : ℕ} (t : maximalIdeal R ^ n ≤ J) :
    Function.Injective (J.subtype.lTensor M) := by
  have e := LinearMap.exact_subtype_ker_map p
  have z := lTensor_injective_of_exact_of_exact_of_rTensor_injective
    (LinearMap.exact_subtype_mkQ (maximalIdeal R)) (maximalIdeal R).mkQ_surjective
    e hp ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).mp h)
    (Module.Flat.lTensor_preserves_injective_linearMap _ p.ker.subtype_injective)
  exact injective p.ker.subtype p hp e z J t

include S in
theorem flat_iff_maximal [IsNoetherianRing S] [Module.Finite S M] :
    Module.Flat R M ↔ Function.Injective ((maximalIdeal R).subtype.lTensor M) := by
  constructor
  · intro e
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (maximalIdeal R).subtype_injective
  · intro h
    let p := Finsupp.linearCombination R (id : M → M)
    have hp : Function.Surjective p := fun x =>
      ⟨Finsupp.single x 1,by simp [p]⟩
    exact flat_of_open S fun J _ t => open_of_maximal p hp h J t
end Oka.Grauert.Flatness
