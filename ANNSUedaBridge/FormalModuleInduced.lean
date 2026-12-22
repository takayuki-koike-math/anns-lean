module

public import ANNSUedaBridge.FormalModuleTrunc
public import Mathlib.RingTheory.AdicCompletion.Exactness

/-! # ANNS IV.2.19. Separation in the induced topology, at one specified finite order -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalPrinciple.Change.ModuleTower
open Tower
variable {A : Type} [CommRing A] {I : Ideal A} {m n : ℕ}
    {M N P : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup P] [Module A P]

/-- A finite-order inclusion. Its validity will be spread to an open
neighborhood for these two fixed integers only. -/
def Bound (I : Ideal A) (f : M →ₗ[A] N) (m n : ℕ) : Prop :=
  ∀ x : M, f x ∈ part I N m → x ∈ part I M n

theorem bound [IsNoetherianRing A] [Module.Finite A N] (I : Ideal A)
    (f : M →ₗ[A] N) (hf : Injective f) (n : ℕ) : ∃ m : ℕ, n ≤ m ∧ Bound I f m n := by
  obtain ⟨k,h⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range f)
  refine ⟨n+k,Nat.le_add_right _ _,?_⟩
  intro x hx
  have t : f x ∈ (I ^ (n+k+1) • ⊤ : Submodule A N) ⊓ LinearMap.range f :=
    ⟨hx, x, rfl⟩
  rw [h _ (by omega),show n+k+1-k = n+1 by omega] at t
  have u : f x ∈ (part I M n).map f := by
    rw [part,Submodule.map_smul'',Submodule.map_top]
    exact (smul_mono_right _ inf_le_right : I ^ (n+1) • ((I ^ k • ⊤ : Submodule A N) ⊓ LinearMap.range f) ≤ I ^ (n+1) • LinearMap.range f) t
  obtain ⟨y,hy,e⟩ := u
  exact hf e ▸ hy

theorem eq_reduce {x y : M} :
    reduce I M n x = reduce I M n y ↔ x - y ∈ part I M n :=
  Submodule.Quotient.eq _

theorem refine_rep {z : AdicCompletion I M} {x : M} {f : M →ₗ[A] N}
    (d : n ≤ m) (b : Bound I f m n)
    (t : trunc I N m (AdicCompletion.map I f z) = reduce I N m (f x)) :
    trunc I M n z = reduce I M n x := by
  obtain ⟨y,h⟩ := exists_rep z m
  have e := eq_reduce.mp ((map_rep f h).symm.trans t)
  exact (lower h d).trans (eq_reduce.mpr (b _ (by rwa [map_sub])))

theorem part_lift (I : Ideal A) (f : M →ₗ[A] N) (hf : Surjective f)
    {y : N} (hy : y ∈ part I N n) : ∃ x ∈ part I M n, f x = y := by
  change y ∈ (part I M n).map f
  rwa [part,Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr hf]

theorem zero_reduce {x : M} :
    reduce I M n x = 0 ↔ x ∈ part I M n :=
  Submodule.Quotient.mk_eq_zero _

end FormalPrinciple.Change.ModuleTower
end
end ANNS.ChapterIV.JetTopology
