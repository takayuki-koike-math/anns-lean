module

public import Oka.DepthTerminal
public import Oka.FlatnessResidue
public import Oka.FlatConePure

/-! Multiples and the residue injectivity test in a tower of modules. -/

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
variable [Module A M] [IsScalarTower A R M] [Module A N] [IsScalarTower A R N]
variable [Module A L] [IsScalarTower A R L]

theorem multiples (I : Ideal A) (w : M) :
    w ∈ I.map (algebraMap A R) • (⊤ : Submodule R M) ↔
    w ∈ I • (⊤ : Submodule A M) := by
  constructor
  · intro h
    refine Submodule.smul_induction_on h ?_ (fun _ _ a b => Submodule.add_mem _ a b)
    intro r hr n _
    have t : r ∈ I • (⊤ : Submodule A R) := by
      rw [Ideal.smul_top_eq_map]
      exact hr
    refine Submodule.smul_induction_on t ?_ ?_
    · intro x hx y _
      rw [smul_assoc]
      exact Submodule.smul_mem_smul hx Submodule.mem_top
    · intro x y a b
      rw [add_smul]
      exact Submodule.add_mem _ a b
  · intro h
    refine Submodule.smul_induction_on h ?_ (fun _ _ a b => Submodule.add_mem _ a b)
    intro x hx n _
    rw [← algebraMap_smul R x n]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hx) Submodule.mem_top

theorem reflects_map (I : Ideal A) :
    Reflects f (I.map (algebraMap A R)) ↔ Reflects (f.restrictScalars A) I := by
  simp only [Reflects,multiples,LinearMap.restrictScalars_apply]

theorem injective_tower {I : Ideal A} (b : Function.Surjective (algebraMap R B))
    (e : RingHom.ker (algebraMap R B) = I.map (algebraMap A R)) :
    Function.Injective (f.baseChange B) ↔
      Function.Injective ((f.restrictScalars A).lTensor (A ⧸ I)) := by
  rw [injective_iff b,e,reflects_map,reflects_iff]
end Oka.Grauert.Depth
