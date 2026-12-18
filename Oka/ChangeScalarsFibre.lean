module

public import Oka.ChangeScalarsDetection

/-! From surjectivity or bijectivity modulo an ideal to base change after extending scalars. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ChangeScalars
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing TensorProduct
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N P Q : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
variable [Module R M] [Module S N] [Module R P] [Module S Q]
variable {φ : R →+* S} (v : M →ₛₗ[φ] N)
open scoped TensorProduct

variable (I : Ideal R) (J : Ideal S)
variable (l : ∀ r ∈ I, φ r ∈ J) (r : ∀ s : S, ∃ a, s - φ a ∈ J)

include l r in
theorem reflect (h : ∀ x, v x ∈ J • (⊤ : Submodule S N) → x ∈ I • (⊤ : Submodule R M)) :
    let _ := φ.toAlgebra
    ∀ z : S ⊗[R] M, extend v z ∈ J • (⊤ : Submodule S N) →
      z ∈ J • (⊤ : Submodule S (S ⊗[R] M)) := by
  let _ := φ.toAlgebra
  intro _ z hz
  obtain ⟨x,hx⟩ := residue (M := M) J r z
  have he := Submodule.mem_map_of_mem (f := extend v) hx
  rw [Submodule.map_smul'',map_sub,on_unit] at he
  have ht : extend v z - v x ∈ J • (⊤ : Submodule S N) :=
    Submodule.smul_mono le_rfl le_top he
  have hm := Submodule.sub_mem _ hz ht
  rw [sub_sub_cancel] at hm
  have m := Submodule.add_mem _ hx (one_smul_mem I J x (h x hm) l)
  rwa [sub_add_cancel] at m

include l r in
theorem bijective [Module.Finite R M] [Module.Finite S N] [Module.Projective S N]
    (hj : J ≤ Ring.jacobson S)
    (a : ∀ y : N, ∃ x, y - v x ∈ J • (⊤ : Submodule S N))
    (b : ∀ x, v x ∈ J • (⊤ : Submodule S N) → x ∈ I • (⊤ : Submodule R M)) :
    let _ := φ.toAlgebra
    Function.Bijective (extend v) := by
  let _ := φ.toAlgebra
  have t := onto v J hj a
  exact ⟨projective J hj (extend v) t (fun x hx =>
    reflect v I J l r b x (hx.symm ▸ Submodule.zero_mem _)),t⟩
end Oka.Grauert.ChangeScalars
