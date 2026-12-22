module

public import ANNSUedaBridge.FormalTensorFree

/-! # ANNS IV.2.19. Artin–Rees for intersections and approximation of solutions -/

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
namespace FormalPrinciple.Change.FormalSpace.Completed.Division
open Tower ModuleTower
variable {A : Type} [CommRing A] {I : Ideal A} {m n : ℕ}
    {M N P : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup P] [Module A P]

variable {I₀ K T : Type} [Fintype I₀] [Fintype K] [Fintype T]

open scoped Pointwise

/-- The order at which the ambient topology induces a prescribed
neighborhood in the submodule. -/
def Induces (I : Ideal A) (P : Submodule A M) (m n : ℕ) : Prop :=
  part I M m ⊓ P ≤ I ^ (n+1) • P

theorem Induces.mono {P : Submodule A M} {l : ℕ}
    (h : Induces I P m n) (e : m ≤ l) : Induces I P l n :=
  le_trans (inf_le_inf (Submodule.smul_mono_left
    (Ideal.pow_le_pow_right (Nat.succ_le_succ e))) le_rfl) h

theorem induction_order [IsNoetherianRing A] [Module.Finite A M] (I : Ideal A)
    (P : Submodule A M) (n : ℕ) : ∃ m, n ≤ m ∧ Induces I P m n := by
  obtain ⟨k,h⟩ := Ideal.exists_pow_inf_eq_pow_smul I P
  refine ⟨n+k,Nat.le_add_right _ _,?_⟩
  rw [Induces,part,h _ (by omega),show n+k+1-k = n+1 by omega]
  exact smul_mono_right _ inf_le_right

theorem approximate_kernel [IsNoetherianRing A] [Module.Finite A N]
    (I : Ideal A) (f : M →ₗ[A] N) (a : ℕ → M)
    (c : ∀ m, n ≤ m → a m - a n ∈ part I M n)
    (t : ∀ m, f (a m) ∈ part I N m) :
    a n ∈ LinearMap.ker f ⊔ part I M n := by
  obtain ⟨m,u,h⟩ := induction_order I (LinearMap.range f) n
  have d : f (a m) ∈ (part I M n).map f := by
    rw [map_part]
    exact h ⟨t m,a m,rfl⟩
  obtain ⟨v,hv,e⟩ := d
  apply Submodule.mem_sup.mpr
  exact ⟨a m - v,LinearMap.mem_ker.mpr (by rw [map_sub,e,sub_self]),
    v - (a m - a n),(part I M n).sub_mem hv (c m u), by abel⟩

theorem intersection_formula (T : P →ₗ[A] M) (f : M →ₗ[A] N) :
    Submodule.map T (LinearMap.ker (f.comp T)) =
      LinearMap.range T ⊓ LinearMap.ker f := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨⟨v,rfl⟩,hv⟩
  · rintro ⟨⟨v,rfl⟩,hv⟩
    exact ⟨v,hv,rfl⟩

omit [Fintype T] in
theorem intersection_span (t : K → M) (f : M →ₗ[A] N) (r : T → K → A)
    (e : LinearMap.ker (f.comp (linMap t)) = Submodule.span A (Set.range r)) :
    Submodule.span A (Set.range t) ⊓ LinearMap.ker f =
      Submodule.span A (Set.range fun j => linMap t (r j)) := by
  rw [← range_linMap,← intersection_formula,e,Submodule.map_span,← Set.range_comp]
  rfl


end FormalPrinciple.Change.FormalSpace.Completed.Division
end
end ANNS.ChapterIV.JetTopology
