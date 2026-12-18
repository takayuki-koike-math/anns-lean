module

public import Oka.CoordinateKernel

/-! The coordinate germs form a weakly regular sequence in any order and in arbitrary finite dimension, including dimension zero. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Grauert.Coordinate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Oka Oka.HolGerm Oka.Cartan RingTheory.Sequence
variable {I : Type} [Fintype I] {i j : I} {l : List I}

theorem regular_mod (h : i ∉ l) :
    IsSMulRegular (GermRing I ⧸ ideal l) (variableAt i) := by
  intro x y e
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  dsimp only at e
  rw [← Submodule.Quotient.mk_smul,← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq,mem_iff,smul_eq_mul,smul_eq_mul,← mul_sub,map_mul,
    evaluate_variable,ite_eq_right h] at e
  exact (Submodule.Quotient.eq _).mpr ((mem_iff _).mpr
    ((mul_eq_zero.mp e).resolve_left (variable_ne_zero i)))

theorem smul_top (l : List I) :
    ideal l • (⊤ : Submodule (GermRing I) (GermRing I)) = ideal l :=
  Ideal.mul_top _

theorem regular (h : l.Nodup) :
    IsWeaklyRegular (GermRing I) (l.map variableAt) := by
  induction l using List.reverseRecOn with
  | nil => exact IsWeaklyRegular.nil _ _
  | append_singleton l i ih =>
    have t := List.nodup_append.mp h
    have hi : i ∉ l := fun e => t.2.2 i e i (List.mem_singleton_self _) rfl
    rw [List.map_append,List.map_singleton,isWeaklyRegular_append_iff,
      isWeaklyRegular_singleton_iff]
    refine ⟨ih t.1,?_⟩
    change IsSMulRegular (GermRing I ⧸ ideal l • (⊤ : Submodule (GermRing I) (GermRing I)))
      (variableAt i)
    rw [smul_top]
    exact regular_mod hi
end Oka.Grauert.Coordinate
