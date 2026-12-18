module

public import Oka.FlatnessSeparation

/-! Local criterion for flatness for finite modules over Noetherian local algebras, with no finiteness assumption over the base. -/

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


variable [IsNoetherianRing R] [IsNoetherianRing S] [Module.Finite S M]

include S

theorem flat_of_open
    (h : ∀ J : Ideal R, ∀ n : ℕ, maximalIdeal R ^ n ≤ J →
      Function.Injective (J.subtype.lTensor M)) : Module.Flat R M := by
  rw [Module.Flat.iff_lTensor_injective]
  intro I _
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact tensor_separated S x (adic (maximalIdeal R) I (fun j => h _ j le_sup_right) hx)

theorem flat_of_weak {l : List R} (w : IsWeaklyRegular M l)
    (s : Ideal.ofList l = maximalIdeal R) : Module.Flat R M :=
  flat_of_open S fun J _ t => injective_of_weak w s J t

theorem flat_iff_weak {l : List R} (r : IsWeaklyRegular R l)
    (s : Ideal.ofList l = maximalIdeal R) : Module.Flat R M ↔ IsWeaklyRegular M l :=
  ⟨fun _ => RegularSequence.on_flat r,fun w => flat_of_weak S w s⟩
end Oka.Grauert.Flatness
