module

public import Oka.FibreDimensionGeneric
public import Oka.AnalyticSetsDifference

/-! Finite Boolean combinations of global analytic sets, written as finite unions of differences. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Constructible
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 210000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}

inductive Formula (X : AnalyticSpace) : Set X → Prop where
  | piece {A B : Set X} : AnalyticSubset X.A A → AnalyticSubset X.A B → Formula X (A \ B)
  | union {A B : Set X} : Formula X A → Formula X B → Formula X (A ∪ B)

theorem of_analytic (a : AnalyticSubset X.A E) : Formula X E := by
  simpa only [Set.sdiff_empty] using Formula.piece a (AnalyticSets.empty X.A)

theorem Formula.inter (a : Formula X E) (b : Formula X F) : Formula X (E ∩ F) := by
  induction a with
  | @piece A B t l =>
    induction b with
    | @piece C D h i =>
      rw [show (A \ B) ∩ (C \ D) = (A ∩ C) \ (B ∪ D) by ext x; simp only
        [Set.mem_inter_iff,Set.mem_sdiff,Set.mem_union]; tauto]
      exact Formula.piece (AnalyticSets.inter t h) (AnalyticSets.union l i)
    | union _ _ u v =>
      rw [inter_union_distrib_left]
      exact u.union v
  | union _ _ u v =>
    rw [union_inter_distrib_right]
    exact u.union v

theorem Formula.compl (a : Formula X E) : Formula X Eᶜ := by
  induction a with
  | @piece A B t l =>
    rw [show (A \ B)ᶜ = (univ \ A) ∪ B by ext x; simp only
      [Set.mem_compl_iff,Set.mem_sdiff,Set.mem_univ,Set.mem_union]; tauto]
    exact (Formula.piece (analytic_univ _) t).union (of_analytic l)
  | union _ _ u v =>
    rw [compl_union]
    exact u.inter v

theorem Formula.diff (a : Formula X E) (b : Formula X F) : Formula X (E \ F) :=
  a.inter b.compl

theorem Formula.closure (a : Formula X E) : AnalyticSubset X.A (_root_.closure E) := by
  induction a with
  | piece t l => exact AnalyticSets.difference X.atlas t l
  | union _ _ u v =>
    rw [closure_union]
    exact AnalyticSets.union u v
end Oka.Grauert.AnalyticSpace.Constructible
