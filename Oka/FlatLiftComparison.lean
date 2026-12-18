module

public import Oka.FlatLiftLevels

/-! Descent from additive finite-order transport to the full tensor isomorphism using the two formal comparison estimates. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FlatLift
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open FibreTensor
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
variable {φ : R →+* S} {I : Ideal R} {J L : Ideal S}
variable {P Q W : Type} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup W]
variable (v : M →ₛₗ[φ] N) (b : Factorization φ I J L)
open scoped TensorProduct

variable (F : Levels M) (G : Levels N) (I : Ideal R) (J : Ideal S)
variable (l : ∀ x ∈ I, φ x ∈ J) (f : Factors φ I J)
variable (u : Estimates F I) (u' : Estimates G J)
variable (t : Transports v F G I J)

include f u t in
theorem surjective [Module.Finite S N] (h : J ≤ Ring.jacobson S)
    (k : ∃ n, ∀ z, G.send n z = 0 → z ∈ J • (⊤ : Submodule S N)) :
    Function.Surjective (ChangeScalars.extend v) := by
  obtain ⟨n,hn⟩ := k
  obtain ⟨a,ha,_,down⟩ := u n
  obtain ⟨m,hm,⟨c⟩⟩ := f n a ha
  obtain ⟨r,s,_,e,z⟩ := t ha hm c
  exact onto v c (F.send n) (F.down ha) (G.send n) r s down e z J h hn

include f u t l in
theorem injective [IsLocalRing S] [IsNoetherianRing S] [Module.Finite R M]
    (j : J ≠ ⊤) : Function.Injective (ChangeScalars.extend v) := by
  let _ := φ.toAlgebra
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  rw [← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing J j]
  refine le_iInf (fun n => ?_)
  obtain ⟨a,ha,ka,_⟩ := u n
  obtain ⟨m,hm,⟨c⟩⟩ := f n a ha
  obtain ⟨r,_,e,_⟩ := t ha hm c
  have i : Ideal.map φ (I ^ n) ≤ J ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr l) n
  exact kernel v c (F.send a) r e (I ^ n) (Ideal.map_le_iff_le_comap.mp i) ka

include f u t l u' in
theorem bijective [IsLocalRing S] [IsNoetherianRing S] [Module.Finite R M] [Module.Finite S N]
    (j : J ≠ ⊤) : Function.Bijective (ChangeScalars.extend v) := by
  have k : J ≤ Ring.jacobson S := by
    rw [← Ideal.jacobson_bot,IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact IsLocalRing.le_maximalIdeal j
  obtain ⟨a,_,ha,_⟩ := u' 1
  rw [pow_one] at ha
  exact ⟨injective v F G I J l f u t j,surjective v F G I J f u t k ⟨a,ha⟩⟩
end Oka.Grauert.FlatLift
