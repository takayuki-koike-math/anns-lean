module

public import ANNS.ChapterIII.LocalBlowSeriesCompose

/-! # ANNS III.2.71–72. Finitely many changes across all the towers on each relatively compact open -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1130000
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
open ANNS.ChapterIII.Coherence
open StrictBlowup RegularCenter

attribute [local instance] Parallel.Family.open_enter
variable {F : Parallel.Family ι R}
variable {H : Parallel.Family ι G}

variable {f : Q ⟶ N}

def changes (t : Tower π W) (U : Opens R.space) : Set (ℕ × ℕ) :=
  Prod.mk 0 '' {j : ℕ | ¬ IsoOver (t.edge j) (preOpen (t.initial j) U)}

def shiftStage (p : ℕ × ℕ) := (p.1+1,p.2)

/-- First index: number of preceding limits. Second index: stage inside
the corresponding sequence. Use the lexicographic order on the pairs. -/
def Series.activeStages {R G : LocRingSpC} {π : G ⟶ R} {W : Set R.space} {n : ℕ}
    (a : Series π W n) (U : Opens R.space) : Set (ℕ × ℕ) :=
  match a with
  | .one t => changes t U
  | .cons (π := p) t b => changes t U ∪ shiftStage '' Series.activeStages b (preOpen p U)

theorem Series.index_bound (a : Series π W n) (U : Opens R.space) {p : ℕ × ℕ}
    (e : p ∈ a.activeStages U) : p.1 ≤ n := by
  induction a generalizing p with
  | one t =>
    obtain ⟨k,_,rfl⟩ := e
    exact le_rfl
  | cons t b ih =>
    rcases e with ⟨k,_,rfl⟩|⟨q,hq,rfl⟩
    · exact Nat.zero_le _
    exact Nat.succ_le_succ (ih _ hq)

theorem Series.finite (a : Series π W n) (w : AnalyticSubset R W)
    (d : Dense Wᶜ) (u : IsCompact (closure (U : Set R.space))) :
    (a.activeStages U).Finite := by
  induction a with
  | one t => exact (t.locally_finite u).image _
  | @cons R G N π ψ W k t b ih =>
    have m := t.modification w d
    have v := ih (U := preOpen π U) (analytic_preimage w π) m.dense (compact_preOpen m.proper u)
    exact ((t.locally_finite u).image _).union (v.image _)

/-- The finite decomposition depends on the open, whereas the global
ordering and the final map work simultaneously for all opens. -/
theorem Series.complete (a : Series π (singular R) n)
    (h : IsComplexSpace R) (r : Reduced R) (g : IsComplexManifold G) :
    Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧ OnOpens π (singular R) ∧
    ∀ U : Opens R.space, IsCompact (closure (U : Set R.space)) →
      (a.activeStages U).Finite := by
  have b := a.smoothing h r g
  exact ⟨b.modification,iso_regular b.modification,b.factored.on_opens,
    fun _ => a.finite b.modification.analytic b.modification.downstairs⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
