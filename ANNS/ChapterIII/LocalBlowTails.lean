module

public import ANNS.ChapterIII.LocalBlowLocalLift

/-! # ANNS III.2.71–72. Unique comparison maps from the limit to every stage -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1320000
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

namespace Stabilizing
variable (s : Stabilizing W)

theorem between {n m : ℕ} (v : n ≤ m) :
    ∃! f : s.space m ⟶ s.space n, f ≫ s.map n = s.map m := by
  induction m, v using Nat.le_induction with
  | base =>
    have a := (s.initial n).modification
    exact ⟨𝟙 _,Category.id_comp _,fun _ e => unique_over a a.source a.sourceReduced
      a.dense e (Category.id_comp _)⟩
  | succ m _ ih =>
    obtain ⟨f,b,_⟩ := ih
    have e : (s.edge m ≫ f) ≫ s.map n = s.map (m+1) := by
      rw [Category.assoc,b,← s.next]
    have a := (s.initial (m+1)).modification
    exact ⟨_,e,fun _ q => unique_over (s.initial n).modification a.source a.sourceReduced
      a.dense q e⟩

theorem tail_exists (b : Over π W) (a : Restricts π s.chart) (n : ℕ) :
    ∃! f : G ⟶ s.space n, f ≫ s.map n = π := by
  apply lift_local (s.initial n).modification b.source b.sourceReduced b.dense
  intro x
  obtain ⟨k,t⟩ := s.covers (π.val.base x)
  let m := max n k
  have c : π.val.base x ∈ (s.chart m).region := by
    rw [s.chart_region]
    exact s.increases (le_max_right _ _) t
  obtain ⟨f,v,_⟩ := s.between (le_max_left n k)
  obtain ⟨D⟩ := a m
  refine ⟨_,D.lift,(s.square m).lift ≫ f,D.immersion,D.above c,?_⟩
  rw [Category.assoc,v,(s.square m).comm,D.comm]

def tail (b : Over π W) (a : Restricts π s.chart) (n : ℕ) : G ⟶ s.space n :=
  (s.tail_exists b a n).choose

theorem factor (b : Over π W) (a : Restricts π s.chart) (n : ℕ) :
    s.tail b a n ≫ s.map n = π :=
  (s.tail_exists b a n).choose_spec.1

theorem tail_next (b : Over π W) (a : Restricts π s.chart) (n : ℕ) :
    s.tail b a (n+1) ≫ s.edge n = s.tail b a n := by
  apply (s.tail_exists b a n).unique _ (s.factor b a n)
  rw [Category.assoc,← s.next,s.factor]

theorem tail_square (b : Over π W) (a : Restricts π s.chart) (n : ℕ)
    (D : Square (s.chart n).incl (s.chart n).proj π) :
    D.lift ≫ s.tail b a n = (s.square n).lift := by
  have p := (s.chart n).proper
  apply unique_over (s.initial n).modification p.source p.sourceReduced (s.chart n).dense
  · rw [Category.assoc,s.factor,D.comm]
    rfl
  exact (s.square n).comm

end Stabilizing

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
