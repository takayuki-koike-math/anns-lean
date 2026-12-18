module

public import Oka.AnalyticFiltrationPieces

/-! Local finiteness, countability, and compact bounds for connected strata and their closures. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.AnalyticFiltration
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 245000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension Constructible
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}
variable {x : X} {m : ℕ}
variable (P : AnalyticFiltration X)

theorem finite_closures (h : IsCompact K) :
    {i : P.Index | (closure (P.piece i) ∩ K).Nonempty}.Finite := by
  obtain ⟨n,U,u,t⟩ := P.compact h
  let D (m : ℕ) := {E : components X.A (P.level m) | (E.val ∩ K).Nonempty}
  have a (m : ℕ) : (D m).Finite :=
    (locally_finite X.atlas (P.analytic m)).finite_nonempty_inter_compact h
  apply ((Set.finite_Iio n).sigma (t := D) (fun m _ => a m)).subset
  rintro ⟨m,E⟩ c
  rw [mem_ofPred_eq,closure_piece] at c
  refine ⟨?_,c⟩
  obtain ⟨x,w,r⟩ := c
  exact lt_of_not_ge fun l => disjoint_left.mp (t m l) (E.property.1.2.2 w) (u r)

theorem locallyFinite_closures : LocallyFinite (fun i => closure (P.piece i)) := by
  intro x
  obtain ⟨K,c,l⟩ := exists_compact_mem_nhds x
  exact ⟨K,l,P.finite_closures c⟩

theorem locallyFinite_pieces : LocallyFinite P.piece :=
  Components.shrink _ P.locallyFinite_closures _ (fun _ => subset_closure)

theorem countable_pieces : Countable P.Index :=
  Set.countable_univ_iff.mp (P.locallyFinite_pieces.countable_univ (fun i => (P.piece_connected i).1))

theorem finite_pieces [CompactSpace X] : Finite P.Index := by
  have t := P.locallyFinite_pieces.finite_nonempty_inter_compact isCompact_univ
  apply Set.finite_univ_iff.mp
  exact t.subset (fun i _ => ((P.piece_connected i).1.mono (by simp)))
end Oka.Grauert.AnalyticSpace.AnalyticFiltration
