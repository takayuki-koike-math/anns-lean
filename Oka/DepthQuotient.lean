module

public import Oka.DepthChange

/-! Detecting multiples in a module via any quotient algebra mapping onto the same residue ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Depth
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 198000
open RingTheory Sequence IsLocalRing
open scoped ENat
variable {R : Type} [CommRing R]
variable {M N V L : Type} [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable [AddCommGroup V] [Module R V]
variable [AddCommGroup L] [Module R L]
variable {p q I : Ideal R} {n k d : ℕ} {x : R} {l : List R}
variable {f : M →ₗ[R] N} {g : N →ₗ[R] L}
variable {B : Type} [CommRing B] [Algebra R B] {J : Ideal B}
open scoped TensorProduct

theorem quotient_linear (u : Function.Surjective (algebraMap R B)) (J : Ideal B) :
    ∃ e : B →ₗ[R] R ⧸ J.comap (algebraMap R B), e 1 = 1 ∧ ∀ b ∈ J, e b = 0 := by
  let P := J.comap (algebraMap R B)
  have t : (Algebra.linearMap R B).ker ≤ P.mkQ.ker := by
    intro z hz
    rw [LinearMap.mem_ker,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact show algebraMap R B z ∈ J from (show algebraMap R B z = 0 from hz).symm ▸ J.zero_mem
  obtain ⟨e,a⟩ := factor_surjection (g := Algebra.linearMap R B) u t
  have h (r : R) : e (algebraMap R B r) = Ideal.Quotient.mk P r := LinearMap.congr_fun a r
  refine ⟨e,by simpa only [map_one] using h 1,?_⟩
  intro b hb
  obtain ⟨r,rfl⟩ := u b
  exact (h r).trans ((Ideal.Quotient.eq_zero_iff_mem).mpr hb)

theorem tensor_mem {w : M}
    (a : w ∈ J.comap (algebraMap R B) • (⊤ : Submodule R M)) :
    (1 : B) ⊗ₜ[R] w ∈ J • (⊤ : Submodule B (B ⊗[R] M)) := by
  refine Submodule.smul_induction_on a ?_ ?_
  · intro r hr n _
    rw [TensorProduct.tmul_smul,TensorProduct.smul_tmul',Algebra.smul_def,mul_one]
    have e : algebraMap R B r ∈ J := hr
    have t := Submodule.smul_mem_smul e (show (1 : B) ⊗ₜ[R] n ∈
      (⊤ : Submodule B (B ⊗[R] M)) from Submodule.mem_top)
    rwa [TensorProduct.smul_tmul',smul_eq_mul,mul_one] at t
  · intro x y hx hy
    rw [TensorProduct.tmul_add]
    exact Submodule.add_mem _ hx hy
end Oka.Grauert.Depth
