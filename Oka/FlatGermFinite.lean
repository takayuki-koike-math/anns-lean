module

public import Oka.FlatExactTest

/-! Noetherian rings admit a finite system of generators for the relations of each row. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] {n m : ℕ} {b : Fin n → R} {a : Fin m → Fin n → R}
variable {E : Type} [AddCommGroup E] [Module R E]

theorem finite_equations [IsNoetherianRing R] (b : Fin n → R) :
    ∃ (m : ℕ) (a : Fin m → Fin n → R), Equational R b a := by
  let f := columns (R := R) b
  obtain ⟨m,a,h⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian f.ker)
  refine ⟨m,a,fun x => ?_⟩
  have e : ∑ i, b i • x i = f x := by
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [e,← LinearMap.mem_ker,← h,Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun y => ?_
  rw [eq_comm,funext_iff]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
end Oka.Grauert.Perfect
