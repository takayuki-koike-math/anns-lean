module

public import Oka.DepthParameters

/-! Relative flatness together with regularity through a prescribed order on the closed fibre. -/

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

structure ClosedFibre (A R B : Type) [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [IsLocalRing A] [IsLocalRing B] (n : ℕ) : Prop where
  onto : Function.Surjective (algebraMap R B)
  ker : RingHom.ker (algebraMap R B) = (maximalIdeal A).map (algebraMap A R)
  parameters : HasParameters B n

def Relative (A R B M : Type) [CommRing A] [CommRing R] [CommRing B] [Algebra A R]
    [Algebra R B] [AddCommGroup M] [Module R M] (k : ℕ) : Prop :=
  Over A R M ∧ RegularThrough B (B ⊗[R] M) k

theorem relative_zero : Relative A R B L 0 ↔ Over A R L :=
  ⟨And.left,fun h => ⟨h,through_zero _ _⟩⟩

theorem relative_flat [Module.Flat A R] [Module.Flat R L] :
    Relative A R B L k :=
  ⟨over_flat A,flat_through _⟩
end Oka.Grauert.Depth
