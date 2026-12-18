module

public import Oka.AnalyticFiltrationFinite
public import Oka.AnalyticDimensionDrop

/-! The frontier condition, uniqueness and strict dimension drop for the connected pieces. -/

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
variable {P : AnalyticFiltration X} {i j : P.Index}

theorem Compatible.near (t : P.Compatible) (w : x ∈ P.piece i) :
    ∀ᶠ y in 𝓝 x, y ∈ P.level i.1 → y ∈ P.piece i := by
  filter_upwards [t _ _ le_rfl _ i.2.property x (P.piece_le i w) w.1,
    (P.analytic (i.1+1)).closed.isOpen_compl.mem_nhds w.2] with y b h a
  exact ⟨b a,h⟩

theorem Compatible.incident (t : P.Compatible)
    (w : (P.piece i ∩ closure (P.piece j)).Nonempty) :
    j.1 ≤ i.1 ∧ i.2.val ⊆ j.2.val := by
  obtain ⟨x,h,k⟩ := w
  have v := (P.frontier ⟨x,P.piece_le i h,_root_.closure_mono (P.piece_le j) k⟩).1
  rw [P.closure_piece] at k
  refine ⟨v,i.2.property.1.2.1.identity X.atlas i.2.property.1.1 j.2.property.1.1 h.1 ?_⟩
  exact (t _ _ v _ j.2.property x (P.piece_le i h) k).mono
    (fun _ z e => z (i.2.property.1.2.2 e))

theorem Compatible.same (t : P.Compatible) (w : (P.piece i ∩ closure (P.piece j)).Nonempty)
    (h : j.1 = i.1) : i = j := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  change c = a at h
  subst c
  have g : b.val = d.val := (incomparable _ _).eq b.property d.property (t.incident w).2
  exact congrArg (Sigma.mk a) (Subtype.ext g)

theorem Compatible.unique (t : P.Compatible) (x : X) : ∃! i, x ∈ P.piece i := by
  obtain ⟨i,h⟩ := P.piece_cover x
  exact ⟨i,h,fun j w => t.same ⟨x,w,subset_closure h⟩
    (P.at_most_one (P.piece_le i h) (P.piece_le j w))⟩

theorem Compatible.frontier (t : P.Compatible)
    (w : (P.piece i ∩ closure (P.piece j)).Nonempty) :
    P.piece i ⊆ closure (P.piece j) := by
  rw [P.closure_piece]
  exact sdiff_subset.trans (t.incident w).2

theorem Compatible.proper (t : P.Compatible) (w : (P.piece i ∩ closure (P.piece j)).Nonempty)
    (e : i ≠ j) : j.1 < i.1 ∧ i.2.val ⊂ j.2.val := by
  obtain ⟨v,k⟩ := t.incident w
  have l := lt_of_le_of_ne v (fun h => e (t.same w h))
  refine ⟨l,k,?_⟩
  obtain ⟨x,h,a⟩ := (P.piece_connected j).1
  exact fun u => a (P.antitone l (i.2.property.1.2.2 (u h)))

theorem Compatible.drop (t : P.Compatible)
    (w : (P.piece i ∩ closure (P.piece j)).Nonempty) (e : i ≠ j) (x : X) :
    localDim X.A (closure (P.piece i)) x + 1 ≤ localDim X.A (closure (P.piece j)) x := by
  rw [P.closure_piece,P.closure_piece]
  exact AnalyticDimension.drop X.atlas j.2.property.1.1 j.2.property.1.2.1
    i.2.property.1.1 (t.proper w e).2 x
end Oka.Grauert.AnalyticSpace.AnalyticFiltration
