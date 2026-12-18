module

public import Oka.ChangeScalarsQuotient

/-! A tensor in the ideal multiple can only come from an element of the original ideal multiple. -/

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

variable {I : Ideal R} {J : Ideal S} (h : QuotientTest φ I J)

theorem read_tmul (s : S) (x : M) :
    let _ := φ.toAlgebra
    TensorProduct.lift (bilinear h M) (s ⊗ₜ[R] x) =
      (I • (⊤ : Submodule R M)).mkQ (rep h s • x) := by
  let _ := φ.toAlgebra
  intro _
  rw [TensorProduct.lift.tmul,map_smul]
  rfl

theorem read_unit (x : M) :
    let _ := φ.toAlgebra
    TensorProduct.lift (bilinear h M) ((1 : S) ⊗ₜ[R] x) =
      (I • (⊤ : Submodule R M)).mkQ x := by
  let _ := φ.toAlgebra
  intro _
  rw [read_tmul,reduce (rep h 1) 1 (diff h 1 1 (by rw [map_one,sub_self]; exact J.zero_mem)),one_smul]

theorem read_zero :
    let _ := φ.toAlgebra
    ∀ z : S ⊗[R] M, z ∈ J • (⊤ : Submodule S (S ⊗[R] M)) →
      TensorProduct.lift (bilinear h M) z = 0 := by
  let _ := φ.toAlgebra
  intro _ z hz
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro s hs y hy
    clear hy
    induction y using TensorProduct.inductionOn with
    | tmul t x =>
      rw [TensorProduct.smul_tmul',smul_eq_mul,read_tmul]
      have a : rep h (s*t) ∈ I := by
        have m := diff h (s*t) 0 (by rw [map_zero,sub_zero]; exact J.mul_mem_right t hs)
        rwa [sub_zero] at m
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.smul_mem_smul a Submodule.mem_top)
    | add y z hy hz => rw [smul_add,map_add,hy,hz,add_zero]
  · intro y z hy hz
    rw [map_add,hy,hz,add_zero]

include h in
theorem unit_reflect (x : M) :
    let _ := φ.toAlgebra
    (1 : S) ⊗ₜ[R] x ∈ J • (⊤ : Submodule S (S ⊗[R] M)) →
      x ∈ I • (⊤ : Submodule R M) := by
  let _ := φ.toAlgebra
  intro _ hx
  have e := read_zero h _ hx
  rw [read_unit] at e
  exact (Submodule.Quotient.mk_eq_zero _).mp e
end Oka.Grauert.ChangeScalars
