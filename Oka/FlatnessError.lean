module

public import Oka.FlatnessApproximation

/-! Bounding tensor errors in the adic topology by one application of Artin–Rees. -/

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


theorem error (P : Ideal R) (L : Submodule R N)
    (h : L ≤ P • (⊤ : Submodule R N)) (y : M ⊗[R] L) :
    L.subtype.lTensor M y ∈ P • (⊤ : Submodule R (M ⊗[R] N)) := by
  induction y using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | tmul m v =>
    let a := TensorProduct.mk R M N m
    have t : a v.val ∈ Submodule.map a (P • (⊤ : Submodule R N)) :=
      ⟨v.val,h v.property,rfl⟩
    rw [Submodule.map_smul''] at t
    exact Submodule.smul_mono le_rfl le_top t

theorem adic [IsNoetherianRing R] (P I : Ideal R)
    (h : ∀ j : ℕ, Function.Injective ((I ⊔ P ^ j : Ideal R).subtype.lTensor M))
    {x : M ⊗[R] I} (z : I.subtype.lTensor M x = 0) (n : ℕ) :
    x ∈ P ^ n • (⊤ : Submodule R (M ⊗[R] I)) := by
  obtain ⟨k,hk⟩ := FormalComparison.correction P I.subtype
  let B := P ^ (k + n)
  obtain ⟨y,rfl⟩ := approximation I B z (h (k+n))
  apply error
  intro v hv
  have m : I.subtype v ∈ B := (Submodule.Quotient.mk_eq_zero B).mp hv
  have t : B • (⊤ : Submodule R R) = B := Ideal.mul_top _
  obtain ⟨w,hw,e⟩ := hk k le_rfl n v (t.symm ▸ m)
  rw [(map_eq_zero_iff _ I.subtype_injective).mp hw,sub_zero] at e
  exact e
end Oka.Grauert.Flatness
