module

public import Oka.DepthScalars

/-! Relative flatness of kernels and the local flatness criterion in a tower of rings. -/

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
variable {A : Type} [CommRing A] [Algebra A R]

def Over (A R M : Type) [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup M] [Module R M] : Prop :=
  let _ := Module.compHom M (algebraMap A R)
  Module.Flat A M

theorem over_flat (A : Type) [CommRing A] [Algebra A R] [Module.Flat A R] [Module.Flat R M] :
    Over A R M := by
  let _ := Module.compHom M (algebraMap A R)
  let _ := IsScalarTower.of_compHom A R M
  exact Module.Flat.trans A R M

theorem over_kernel (u : Function.Injective f)
    (a : Function.Exact f g) (v : Function.Surjective g)
    (w : Over A R N) (t : Over A R L) : Over A R M := by
  let _ := Module.compHom M (algebraMap A R)
  let _ := Module.compHom N (algebraMap A R)
  let _ := Module.compHom L (algebraMap A R)
  let _ := IsScalarTower.of_compHom A R M
  let _ := IsScalarTower.of_compHom A R N
  let _ := IsScalarTower.of_compHom A R L
  let _ : Module.Flat A N := w
  let _ : Module.Flat A L := t
  exact Perfect.flat_of_kernel (f.restrictScalars A) (g.restrictScalars A) u v a

theorem over_iff [IsNoetherianRing A] [IsLocalRing A] [IsNoetherianRing R] [IsLocalRing R]
    [IsLocalHom (algebraMap A R)] [Module.Finite R L]
    (b : Function.Surjective (algebraMap R B))
    (e : RingHom.ker (algebraMap R B) = (maximalIdeal A).map (algebraMap A R))
    (u : Function.Injective f) (a : Function.Exact f g) (v : Function.Surjective g)
    (w : Over A R N) : Over A R L ↔ Function.Injective (f.baseChange B) := by
  let _ := Module.compHom M (algebraMap A R)
  let _ := Module.compHom N (algebraMap A R)
  let _ := Module.compHom L (algebraMap A R)
  let _ := IsScalarTower.of_compHom A R M
  let _ := IsScalarTower.of_compHom A R N
  let _ := IsScalarTower.of_compHom A R L
  let _ : Module.Flat A N := w
  rw [injective_tower b e]
  constructor
  · intro t
    let _ : Module.Flat A L := t
    exact Perfect.pure_of_flat (f.restrictScalars A) (g.restrictScalars A) u v a _
  · intro t
    apply (Flatness.flat_iff_maximal (M := L) R).mpr
    exact lTensor_injective_of_exact_of_exact_of_rTensor_injective
      (f₁ := f.restrictScalars A) (f₂ := g.restrictScalars A) a v
      (LinearMap.exact_subtype_mkQ _) (maximalIdeal A).mkQ_surjective
      ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).mp t)
      (Module.Flat.lTensor_preserves_injective_linearMap _ (maximalIdeal A).subtype_injective)
end Oka.Grauert.Depth
