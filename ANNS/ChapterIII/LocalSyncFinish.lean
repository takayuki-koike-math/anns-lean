module

public import ANNS.ChapterIII.LocalSyncGlue

/-! # III.2.72. Principalizing the pullback along a smoothing and selecting the final sequence -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests

open CategoryTheory TopologicalSpace AlgebraicGeometry Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open Modification IdentityGluing OpenRestriction Reduction Cartier Cartier.Pullback
open StrictBlowup.Descent
open scoped Classical
attribute [local instance] OpenLift.incl_open Chart.opened

open Marked Marked.Synchronization
attribute [local instance] Square.immersion
variable {R S T L G N Q P B : LocRingSpC} {n m k l : ℕ}
  {π : T ⟶ R} {ρ : L ⟶ S} {i : G ⟶ R} {j : G ⟶ S}
  {r : Route π k} {s : Route ρ l} {a : Pairs R S}

/-- The ideal to be marked on the smooth space. -/
def liftedSingular (p : Smoothing π) : FiniteIdeal T :=
  ⟨extendIdeal π (singularIdeal R),extend_finite π (singular_coherent p.modification.target).1⟩

theorem lifted_dense (p : Smoothing π) : Dense (liftedSingular p).ideal.supportᶜ := by
  change Dense (extendIdeal π (singularIdeal R)).supportᶜ
  rw [extend_support,singular_support p.modification.target]
  exact p.modification.dense

theorem finish_log (p : Smoothing π) {τ : N ⟶ T}
    (v : LogModification (liftedSingular p).ideal τ) :
    LogModification (singularIdeal R) (τ ≫ π) := by
  have u := v.toModificationByCenters
  change ModificationByCenters τ (extendIdeal π (singularIdeal R)).support at u
  rw [extend_support,singular_support p.modification.target] at u
  have z := p.toModificationByCenters.compose u
  refine ⟨by rwa [singular_support p.modification.target],v.smooth,?_,?_⟩
  · rw [extend_comp]
    exact v.principal.invertible
  have c := v.principal.normal
  change Crossings.Simple N (τ.val.base ⁻¹' (extendIdeal π (singularIdeal R)).support) at c
  rw [extend_support] at c
  exact c

/-- This conclusion includes the recurrence statement for the original
exhaustion and its agreement with one prescribed final morphism. -/
def Selected (R : LocRingSpC) : Prop :=
  ∃ (z : FiniteTests.Sequence R) (G : LocRingSpC) (q : G ⟶ R), z.Nested ∧
    Restricts q z.atIndex ∧ LogModification (singularIdeal R) q ∧ Desingularization q ∧
    ∀ x : R.space, ∀ f : ℕ → ℕ, StrictMono f →
      ∃ U : Opens R.space, x ∈ U ∧ ∀ M : ℕ, ∃ i j, M ≤ i ∧ i < j ∧
        ¬ z.Disagree U (f i) (f j)

theorem select_log (v : LogModification (singularIdeal R) π) : Selected R := by
  obtain ⟨z,a,b⟩ := sequence_from_log v
  exact ⟨z,T,π,a,b,v,v.resolve,a.recurrence⟩

theorem select_histories (p : Smoothing π)
    (accept : {N : LocRingSpC} → {τ : N ⟶ T} → {k : ℕ} → Route τ k → Prop)
    (run : ∀ K : Set T.space, IsCompact K →
      ∃ (N : LocRingSpC) (τ : N ⟶ T) (k : ℕ) (r : Route τ k),
      History (sameBase T) p.smooth ∅ K r ∧ r.Ends (liftedSingular p) 1 ∅ ∧ accept r)
    (cmp : ∀ {N L : LocRingSpC} {τ : N ⟶ T} {ρ : L ⟶ T} {k l : ℕ}
        {r : Route τ k} {s : Route ρ l}, accept r → accept s →
        Together (Pairs.self (sameBase T)) r s) : Selected R := by
  obtain ⟨N,τ,v⟩ := glue_histories p.smooth (liftedSingular p) (lifted_dense p) accept run cmp
  exact select_log (finish_log p v)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests
