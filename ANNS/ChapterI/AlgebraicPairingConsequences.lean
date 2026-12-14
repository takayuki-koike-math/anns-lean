module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Two-sided separation and finiteness from representation of the full dual -/

@[expose] public section
noncomputable section

namespace ANNS.AlgebraicPairing

variable {P Q : Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    (e : P ≃ₗ[ℂ] Module.Dual ℂ Q)

theorem left_zero (x : P) : (∀ y, e x y=0) ↔ x=0 :=
  ⟨fun h ↦ e.injective (by rw [map_zero]; exact LinearMap.ext h),fun h y ↦ by rw [h,map_zero]; rfl⟩

theorem right_zero (y : Q) : (∀ x, e x y=0) ↔ y=0 := by
  constructor
  · intro h
    apply Module.eval_apply_injective ℂ
    rw [map_zero]
    apply LinearMap.ext
    intro f
    obtain ⟨x,rfl⟩ := e.surjective f
    exact h x
  · intro h x
    rw [h,map_zero]

include e in
theorem finite_right [FiniteDimensional ℂ P] : FiniteDimensional ℂ Q := by
  let := e.finiteDimensional
  exact FiniteDimensional.of_injective (Module.Dual.eval ℂ Q) (Module.eval_apply_injective ℂ)

include e in
theorem finite_iff : FiniteDimensional ℂ P ↔ FiniteDimensional ℂ Q :=
  ⟨fun _h ↦ finite_right e,fun _h ↦ e.symm.finiteDimensional⟩

include e in
theorem finrank_eq [FiniteDimensional ℂ P] : Module.finrank ℂ P=Module.finrank ℂ Q := by
  let := finite_right e
  rw [e.finrank_eq]
  exact Subspace.dual_finrank_eq

def transpose [FiniteDimensional ℂ P] : Q ≃ₗ[ℂ] Module.Dual ℂ P := by
  let := finite_right e
  exact (Module.evalEquiv ℂ Q).trans e.dualMap

theorem transpose_apply [FiniteDimensional ℂ P] (x : P) (y : Q) :
    transpose e y x=e x y := rfl

include e in
theorem t2_right [TopologicalSpace Q] (hc : ∀ x, Continuous (e x)) : T2Space Q := by
  let f : Q → P → ℂ := fun y x ↦ e x y
  have hf : Function.Injective f := by
    intro y z h
    apply sub_eq_zero.mp
    apply (right_zero e _).mp
    intro x
    rw [map_sub, sub_eq_zero]
    exact congrFun h x
  exact T2Space.of_injective_continuous hf (continuous_pi hc)

end ANNS.AlgebraicPairing
