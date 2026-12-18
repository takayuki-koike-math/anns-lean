module

public import Oka.ConstructibleClosure

/-! A constructible subset dense on an irreducible analytic subset contains a dense relative analytic open. -/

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

theorem Formula.large (w : Formula X S) (a : AnalyticSubset X.A E)
    (r : Irreducible X.A E) (k : E ⊆ _root_.closure (E ∩ S)) :
    ∃ F, AnalyticSubset X.A F ∧ ¬ E ⊆ F ∧ E \ F ⊆ S := by
  induction w with
  | @piece A B t l =>
    have i : E ⊆ A := k.trans (_root_.closure_minimal
      (fun _ h => h.2.1) t.closed)
    refine ⟨B,l,fun g => ?_,fun _ u => ⟨i u.1,u.2⟩⟩
    have e : E ∩ (A \ B) = ∅ := Set.eq_empty_of_forall_notMem
      fun _ h => h.2.2 (g h.1)
    rw [e,closure_empty] at k
    exact r.1.not_subset_empty k
  | @union A B t l u v =>
    rw [inter_union_distrib_left,closure_union] at k
    rcases r.2 _ _ ((of_analytic a).inter t).closure ((of_analytic a).inter l).closure k with i|i
    · obtain ⟨F,g,h,z⟩ := u i
      exact ⟨F,g,h,z.trans subset_union_left⟩
    obtain ⟨F,g,h,z⟩ := v i
    exact ⟨F,g,h,z.trans subset_union_right⟩

theorem small_complement (w : OnCompacts X S) (a : AnalyticSubset X.A E)
    (r : Irreducible X.A E) (k : E ⊆ closure (E ∩ S)) :
    ¬ E ⊆ closure (E \ S) := by
  obtain ⟨x,hx⟩ := r.1
  obtain ⟨K,c,h⟩ := exists_compact_mem_nhds x
  obtain ⟨A,t,e⟩ := w c
  have i : E ⊆ closure (E ∩ A) := by
    apply r.identity X.atlas a ((of_analytic a).inter t).closure hx
    filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr h)] with y hy l
    apply (closure_iff (E := E ∩ S) ?_).mp (k l)
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hz
    exact and_congr_right (fun _ => e z hz)
  obtain ⟨F,g,l,v⟩ := t.large a r i
  intro d
  apply l
  apply r.identity X.atlas a g hx
  filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr h)] with y hy u
  by_contra z
  apply mem_closure_iff_frequently.mp (d u)
  filter_upwards [mem_interior_iff_mem_nhds.mp hy,g.closed.isOpen_compl.mem_nhds z] with b m n p
  exact p.2 ((e b m).mpr (v ⟨p.1,n⟩))

theorem dense_open (w : OnCompacts X S) (a : AnalyticSubset X.A E)
    (r : Irreducible X.A E) (k : E ⊆ closure (E ∩ S)) :
    ∃ F, AnalyticSubset X.A F ∧ F ⊂ E ∧ closure (E \ F) = E ∧ E \ F ⊆ S := by
  have g := ((analytic a).diff w).closure
  have b := small_complement w a r k
  refine ⟨_,g,⟨_root_.closure_minimal sdiff_subset a.closed,b⟩,r.dense X.atlas a g b,?_⟩
  exact fun _ h => Classical.byContradiction fun l => h.2 (_root_.subset_closure ⟨h.1,l⟩)
end Oka.Grauert.AnalyticSpace.Constructible
