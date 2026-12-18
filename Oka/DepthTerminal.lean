module

public import Oka.DepthSufficient

/-! Freeness over the total local ring from fibre injectivity and a full system of parameters. -/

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

theorem lift_free [IsLocalRing R] [IsLocalRing B] [Module.Finite R M]
    [Module.Finite R N] [Module.Free R N] [Module.Free B (B ⊗[R] L)]
    (b : Function.Surjective (algebraMap R B))
    (a : Function.Exact f g) (v : Function.Surjective g)
    (i : Function.Injective (f.baseChange B)) : Module.Free R L := by
  let _ := IsLocalHom.of_surjective _ b
  have z := projective_eq i (right_exact B a v) (LinearMap.baseChange_surjective B v)
  rw [projective_top] at z
  have t := reflects_back b (reflects_all z.symm (maximalIdeal B))
  rw [IsLocalRing.maximalIdeal_comap] at t
  exact Module.free_of_lTensor_residueField_injective _ g v a (reflects_iff.mp t)

theorem terminal [IsLocalRing R] [IsLocalRing B] [IsNoetherianRing B]
    [Module.Finite R M] [Module.Finite R N] [Module.Free R N] [Module.Finite R L]
    (b : Function.Surjective (algebraMap R B))
    (a : Function.Exact f g) (v : Function.Surjective g)
    (i : Function.Injective (f.baseChange B)) (t : RegularThrough B (B ⊗[R] L) n)
    {r : List B} (w : IsWeaklyRegular B r) (z : Ideal.ofList r = maximalIdeal B)
    (h : r.length ≤ n) : Module.Free R L := by
  let _ := through_free t w z h
  exact lift_free b a v i
end Oka.Grauert.Depth
