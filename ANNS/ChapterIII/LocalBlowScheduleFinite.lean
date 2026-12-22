module

public import ANNS.ChapterIII.LocalBlowSchedule

/-! # ANNS III.2.71–72. Finitely many non-isomorphisms inside all towers on each relatively compact open -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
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

namespace Ordered
variable (o : Ordered s)

theorem finite (c : IsCompact (closure (U : Set R.space))) : (o.stages U).Finite := by
  obtain ⟨m,q⟩ := s.compatible.compact s.cover c
  rw [s.chart_region] at q
  have b (j : ℕ) : ((o.steps j).activeStages (preOpen (s.map j) U)).Finite :=
    (o.steps j).finite (o.analytic j) (o.dense j)
      (compact_preOpen (s.initial j).modification.proper c)
  apply ((Set.finite_Iio m).biUnion (fun j _ => (b j).image (Prod.mk j))).subset
  intro x hx
  obtain ⟨j,h⟩ := mem_iUnion.mp hx
  rcases lt_or_ge j m with t|t
  · exact mem_iUnion₂.mpr ⟨j,t,h⟩
  have l : U ≤ s.region j := fun _ hy => s.increases t (q (subset_closure hy))
  rw [o.stable l,image_empty] at h
  exact h.elim

include o in
theorem initial (n : ℕ) : ∃ m, Nonempty (Series (s.map n) W m) := by
  induction n with
  | zero =>
    obtain ⟨t,_⟩ := Prefix.of_steps (Steps.iso (A := W) o.start)
    exact ⟨0,⟨.one t⟩⟩
  | succ n ih =>
    obtain ⟨m,⟨u⟩⟩ := ih
    rw [s.next]
    exact ⟨_,u.append ((o.steps n).widen (o.subset n)).some⟩

/-- The same limit, the same comparison maps and the same ordering
work for all relatively compact open subsets simultaneously. -/
theorem complete :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (b : ModificationByCenters π W)
      (a : Restricts π s.chart),
      (∀ n, ∃ m, Nonempty (Series (s.map n) W m)) ∧
      (∀ n, s.tail b.modification a n ≫ s.map n = π) ∧
      (∀ n, s.tail b.modification a (n+1) ≫ s.edge n = s.tail b.modification a n) ∧
      ∀ U : Opens R.space, IsCompact (closure (U : Set R.space)) →
        (o.stages U).Finite ∧
        ∀ᶠ n in atTop, IsoOver (s.tail b.modification a n) (preOpen (s.map n) U) ∧
          IsoOver (s.edge n) (preOpen (s.map n) U) := by
  obtain ⟨G,π,b,a⟩ := s.glue
  exact ⟨G,π,b,a,o.initial,s.factor _ _,s.tail_next _ _,
    fun U h => ⟨o.finite h,s.tails_stable _ _ h⟩⟩

end Ordered

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
