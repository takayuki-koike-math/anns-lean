module

public import ANNS.ChapterIII.LocalSyncSupported
public import ANNS.ChapterIII.SyncDimension
public import ANNS.ChapterIII.LocalSyncFirst

/-! # III.2.72. From the dimension induction step to selection for a smoothing -/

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

/-- Conditional only on the dimension step for the smooth marked-ideal
algorithm. No compactness or global dimension bound is imposed. -/
theorem marked_global (v : DimensionStep) (h : IsComplexManifold R)
    (A : FiniteIdeal R) (d : Dense A.ideal.supportᶜ) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogModification A.ideal π := by
  apply log_of_methods h A d [] (fun _ : Unit => v.marked) (fun _ _ => v.marked_agrees)
  intro K hc
  exact ⟨(),v.marked_solves (same_generated R) (OrderedBoundary.empty _ h)
    (same_keeps A) hc (by decide) (fun x _ => stalk_ne_bot d (A.ideal.finite_iff.mp A.finite x))⟩

/-- Retain the initial smoothing as a factor of the final map. -/
theorem refine_smoothing (v : DimensionStep) (p : Smoothing π) :
    ∃ (N : LocRingSpC) (τ : N ⟶ T), LogModification (extendIdeal π (singularIdeal R)) τ ∧
      LogModification (singularIdeal R) (τ ≫ π) ∧ Desingularization (τ ≫ π) := by
  obtain ⟨N,τ,t⟩ := marked_global v p.smooth (liftedSingular p) (lifted_dense p)
  have u := finish_log p t
  exact ⟨N,τ,t,u,u.resolve⟩

theorem select_dimension (v : DimensionStep) (p : Smoothing π) : Selected R := by
  obtain ⟨N,τ,_,t,_⟩ := refine_smoothing v p
  exact select_log t

/-- Adjacent comparisons suffice in the smoothing phase, which need
not have a principalized ideal or a simple boundary on any member. -/
theorem select_adjacent (v : DimensionStep) (h : IsComplexSpace R) (hr : Reduced R)
    (F : ℕ → LocalBlowups.Chart (singular R)) (cover : Covers F)
    (smooth : ∀ n, Smoothing (F n).proj)
    (step : ∀ n, (F n).region ≤ (F (n+1)).region)
    (matchAt : ∀ n, ∀ x ∈ (F n).region, x ∈ singular R → MatchedAt (F n) (F (n+1)) x) :
    Selected R := by
  obtain ⟨G,π,p,_⟩ := smooth_adjacent h hr F cover smooth step matchAt
  exact select_dimension v p

/-- The alternative direct route for finite maps that already resolve
the singular ideal. It needs no method for general marked ideals. -/
theorem select_recurrent (z : FiniteTests.Sequence R) (h : IsComplexSpace R) (hr : Reduced R)
    (a : ∀ x ∈ singular R, 1 < Dimension.localDim R x → ∀ f : ℕ → ℕ, StrictMono f →
      ∃ U : Opens R.space, x ∈ U ∧ ∀ N : ℕ, ∃ m n, N ≤ m ∧ m < n ∧
        U ≤ (z.atIndex (f m)).region ∧ U ≤ (z.atIndex (f n)).region ∧
        ∀ y ∈ U, y ∈ singular R → 1 < Dimension.localDim R y →
          MatchedAt (z.atIndex (f m)) (z.atIndex (f n)) y) : Selected R := by
  obtain ⟨d⟩ := z.extract_synchronized h a
  obtain ⟨G,π,t,_⟩ := d.realize h hr
  exact select_log t

/-- This independent case uses neither the dimension step nor a smoothing. -/
theorem select_low (h : IsComplexSpace R) (hr : Reduced R)
    (d : ∀ x ∈ singular R, Dimension.localDim R x ≤ 1) : Selected R := by
  obtain ⟨z⟩ := sequence_exists h hr
  obtain ⟨a⟩ := z.arbitrary_low h d
  obtain ⟨T,π,t,_⟩ := a.realize h hr
  exact select_log t

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests
