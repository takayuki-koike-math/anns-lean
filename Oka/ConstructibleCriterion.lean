module

public import Oka.ConstructibleControl
public import Oka.ConstructiblePiece

/-! A map is constructible on compact sets exactly when it is generically constant on every irreducible analytic subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Constructible
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 285000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}

def GenericOnComponents (X : AnalyticSpace) {α : Type} (H : X → α) : Prop :=
  ∀ E : Set X, AnalyticSubset X.A E → Irreducible X.A E →
    ∃ (b : α) (F : Set X), AnalyticSubset X.A F ∧ F ⊂ E ∧ ∀ x ∈ E \ F, H x = b

theorem controlled_bounded (h : GenericOnComponents X H) (c : IsCompact K)
    (a : AnalyticSubset X.A E) (u : Bounded X.A E d) : Controlled H E K := by
  induction d generalizing E with
  | zero =>
    apply controlled_components a c
    intro T m
    obtain ⟨b,r,i⟩ := m.1
    obtain ⟨x,hx⟩ := r.1
    have e := zero_irreducible X.atlas b r (u.subset i)
    exact controlled_constant (of_analytic b) (H x) fun _ l => congrArg H (e l hx)
  | succ d ih =>
    apply controlled_components a c
    intro T m
    obtain ⟨b,r,i⟩ := m.1
    obtain ⟨v,F,t,l,w⟩ := h T b r
    have j := ih t (proper_bound X.atlas b r (u.subset i) t l)
    have e := (controlled_constant (K := K) (Formula.piece b t) v w).union j
    rwa [sdiff_union_of_subset l.1] at e

theorem of_generic (h : GenericOnComponents X H) : Stratified X H := by
  have w (K : Set X) (c : IsCompact K) : Controlled H univ K := by
    apply controlled_components (analytic_univ _) c
    intro T m
    obtain ⟨_,u⟩ := PureDim.of_irreducible X.atlas m.1.1 m.1.2.1
    exact controlled_bounded h c m.1.1 u.bounded
  constructor
  · intro K c
    simpa only [univ_inter] using (w K c).finite
  intro b K c
  simpa only [univ_inter] using (w K c).level b

theorem stratified_iff : Stratified X H ↔ GenericOnComponents X H := by
  refine ⟨fun s E a r => ?_,of_generic⟩
  obtain ⟨b,F,t,l,_,w⟩ := s.generic a r
  exact ⟨b,F,t,l,w⟩
end Oka.Grauert.AnalyticSpace.Constructible
