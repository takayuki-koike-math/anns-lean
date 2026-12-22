module

public import ANNS.ChapterIII.LocalBlowScheduleFinite

/-! # ANNS III.2.71–72. A last tower after the limit and local finiteness in the combined order -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1290000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
attribute [local instance] Chart.opened
variable {C D E : Chart W} {P₀ : ι → Chart W}
variable {τ : N ⟶ R} {p q : T ⟶ G} {s : Stabilizing W}

/-- All stages in one fixed order. A countable succession of finite
lists of towers stabilizes on the base. After its limit one further
tower is allowed. All its centers must still lie above W. -/
structure Completion (π : G ⟶ R) (W : Set R.space) where
  chain : Stabilizing W
  order : Ordered chain
  middle : LocRingSpC
  proj : middle ⟶ R
  proper : ModificationByCenters proj W
  agrees : Restricts proj chain.chart
  last : G ⟶ middle
  tower : Tower last (proj.val.base ⁻¹' W)
  factor : last ≫ proj = π

namespace Completion
variable (u : Completion π W)

include u in
theorem modification : ModificationByCenters π W := by
  rw [← u.factor]
  have q := u.proper.modification
  exact u.proper.compose
    ⟨u.tower.modification (analytic_preimage q.analytic _) q.dense,of_tower u.tower⟩

/-- Indices in the first summand have the lexicographic order.
Indices in the second follow the entire first summand. -/
def stages (U : Opens R.space) : Set ((ℕ × ℕ × ℕ) ⊕ ℕ) :=
  Sum.inl '' u.order.stages U ∪ Sum.inr ''
    {n : ℕ | ¬ IsoOver (u.tower.edge n) (preOpen (u.tower.initial n) (preOpen u.proj U))}

theorem finite (c : IsCompact (closure (U : Set R.space))) : (u.stages U).Finite :=
  ((u.order.finite c).image _).union ((u.tower.locally_finite
    (U := preOpen u.proj U) (compact_preOpen u.proper.modification.proper c)).image _)

theorem complete (t : Completion π (singular R)) (g : IsComplexManifold G) :
    Smoothing π ∧ IsoOver π (smoothOpen R) ∧ OnOpens π (singular R) ∧
    ∀ U : Opens R.space, IsCompact (closure (U : Set R.space)) →
      (t.stages U).Finite := by
  have a := t.modification
  exact ⟨⟨a,g⟩,iso_regular a.modification,a.factored.on_opens,fun _ => t.finite⟩

end Completion

/-- One proper resolution and a fixed order of its blowups, independent
of any choice of relatively compact open set. -/
def OrderedResolution (R : LocRingSpC) : Prop :=
  ∃ (G : LocRingSpC) (π : G ⟶ R), Nonempty (Completion π (singular R)) ∧ IsComplexManifold G

theorem OrderedResolution.complete (a : OrderedResolution R) :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (t : Completion π (singular R)),
      Smoothing π ∧ IsoOver π (smoothOpen R) ∧ OnOpens π (singular R) ∧
      ∀ U : Opens R.space, IsCompact (closure (U : Set R.space)) →
        (t.stages U).Finite := by
  obtain ⟨G,π,⟨t⟩,g⟩ := a
  exact ⟨G,π,t,t.complete g⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
