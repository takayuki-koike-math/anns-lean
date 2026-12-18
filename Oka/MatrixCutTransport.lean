module

public import Oka.MatrixCutSplit
public import Oka.LiftKernelTransport

/-! Transport of the kernel-lifting test along any isomorphism of local rings. -/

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
variable {l : List R}

theorem kernelLift_congr {S : Type} [CommRing S] {φ : R ≃+* S}
    {Q : Ideal S} (w : Q.comap φ.toRingHom = P) :
    KernelLift Q (transport φ A) ↔ KernelLift P A := by
  refine ⟨KernelLift.pull w,?_⟩
  intro r x h
  obtain ⟨v,rfl⟩ := send_onto φ.toRingHom φ.surjective x
  rw [transport_send,send_ideal,w] at h
  obtain ⟨y,hy,k⟩ := r v h
  exact ⟨sendRow φ.toRingHom y,by rw [transport_send,hy,send_zero],
    by rw [← send_sub,send_ideal,w]; exact k⟩

theorem Translation.test {S : Type} [CommRing S] {φ : R ≃+* S}
    {E : Cochains S} (g : Translation φ C E) (s : Presents C j ⊥ A B) :
    Presents E j ⊥ (transport φ A) (transport φ B) := by
  apply g.presents _ s
  ext x
  exact map_eq_zero_iff φ φ.injective
end Oka.Grauert.Perfect
