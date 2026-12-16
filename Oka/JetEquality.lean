module

public import Oka.JetPresentation

/-! A quotient has maximal possible dimension exactly when all relations have coefficients in the given ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetLength
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R V : Type} [CommRing R] [Module ℂ R] [IsScalarTower ℂ R R]
variable [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]
variable {I : Type} [Fintype I] (J : Ideal R) (v : I → V)


def condition : Prop :=
  ∀ a : I → R, Fintype.linearCombination R v a = 0 → ∀ i, a i ∈ J

theorem condition_of_injective (h : Function.Injective (sumMap J v)) : condition J v := by
  intro a ha i
  have hz : reduce J ∘ a = 0 := by
    apply h
    rw [sumMap_reduce,ha,map_zero,map_zero]
  exact (Submodule.Quotient.mk_eq_zero (J.restrictScalars ℂ)).mp (congrFun hz i)

omit [Module ℂ R] [IsScalarTower ℂ R R] [Fintype I] in
theorem coefficients {a : I → R} (ha : a ∈ J • (⊤ : Submodule R (I → R))) :
    ∀ i, a i ∈ J := by
  refine Submodule.smul_induction_on ha ?_ ?_
  · intro z hz w _ i
    exact Ideal.mul_mem_right _ J hz
  · intro a b ha hb i
    exact J.add_mem (ha i) (hb i)

theorem injective_of_condition (h : Function.Surjective (Fintype.linearCombination R v))
    (he : condition J v) : Function.Injective (sumMap J v) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  choose a ha using fun i => Submodule.Quotient.mk_surjective _ (x i)
  have e : reduce J ∘ a = x := funext ha
  rw [← e,sumMap_reduce] at hx
  let d := Fintype.linearCombination R v
  have hm : d a ∈ J • (⊤ : Submodule R V) :=
    (Submodule.Quotient.mk_eq_zero _).mp hx
  have eq : Submodule.map d (J • (⊤ : Submodule R (I → R))) = J • (⊤ : Submodule R V) := by
    rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr h]
  rw [← eq] at hm
  obtain ⟨w,hw,hw'⟩ := hm
  have hz : d (a-w) = 0 := by rw [map_sub,hw',sub_self]
  rw [← e]
  funext i
  apply (Submodule.Quotient.mk_eq_zero (J.restrictScalars ℂ)).mpr
  have h1 : a i - w i ∈ J := he _ hz i
  exact (sub_add_cancel (a i) (w i)) ▸ J.add_mem h1 (coefficients J hw i)

theorem equality_iff (h : Function.Surjective (Fintype.linearCombination R v))
    (hj : FiniteDimensional ℂ (scalars J)) :
    Module.finrank ℂ (pieces J V) = Fintype.card I * Module.finrank ℂ (scalars J) ↔
      condition J v := by
  have := finite J v h hj
  rw [← source_dimension J I hj]
  constructor
  · intro e
    exact condition_of_injective J v
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.symm).mpr (onto J v h))
  · intro he
    exact (LinearEquiv.ofBijective (sumMap J v) ⟨injective_of_condition J v h he,
      onto J v h⟩).finrank_eq.symm

end Oka.Grauert.JetLength
