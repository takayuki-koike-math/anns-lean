module

public import Oka.LiftKernelRelations

/-! Kernel lifting and the bottom comparison over isomorphic local rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] {I J K L : Type}
variable {C E : Cochains R} {j : ℕ} {P : Ideal R} {t : R}
variable {A : (I → R) →ₗ[R] (J → R)} {B : (J → R) →ₗ[R] (K → R)}

variable {S : Type} [CommRing S] {φ : R ≃+* S} {Q : Ideal S}

theorem KernelLift.pull (w : Q.comap φ.toRingHom = P)
    (h : KernelLift Q (transport φ A)) : KernelLift P A := by
  intro x hx
  have a : Inside Q (transport φ A (sendRow φ.toRingHom x)) := by
    rw [transport_send,send_ideal,w]
    exact hx
  obtain ⟨y,hy,he⟩ := h _ a
  obtain ⟨v,rfl⟩ := send_onto φ.toRingHom φ.surjective y
  rw [transport_send] at hy
  rw [← send_sub,send_ideal,w] at he
  exact ⟨v,funext fun i => φ.injective ((congrFun hy i).trans (map_zero φ).symm),he⟩

theorem Translation.initial_law {D : Cochains S} (u : Translation φ C D)
    (w : Q.comap φ.toRingHom = P) (h : InitialLaw D Q) : InitialLaw C P := by
  have e : (⊥ : Ideal S).comap φ.toRingHom = ⊥ := by
    ext x
    exact map_eq_zero_iff φ φ.injective
  intro I J K A B s
  exact KernelLift.pull w (h (u.presents e s))
end Oka.Grauert.Perfect
