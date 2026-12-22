module

public import ANNS.ChapterIII.LocalSyncRetained
public import ANNS.ChapterIII.SyncHistory
public import ANNS.ChapterIII.MarkedExceptionalLog

/-! # III.2.72. From a retained history of order one to a finite log resolution -/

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

open Crossings
variable {A : FiniteIdeal R} {h : IsComplexManifold R} {Γ : Comparisons R}
  {K : Set R.space}

/-- The terminal ideal is the exceptional product. An empty initial boundary
is enough, so that no component of an auxiliary divisor has to be removed. -/
theorem cleared_principal (b : History Γ h ∅ K r) (e : Γ.Generated)
    (f : r.Ends A 1 ∅) : Principalized A.ideal π := by
  have v : History Γ h (covered []) K r := by rwa [covered_nil]
  obtain ⟨a,l⟩ := v.boundary e (OrderedBoundary.empty Γ h)
  have t := a.fixed.labelled.simple
  rw [l,covered_nil,Route.boundary,preimage_empty,empty_union,← f.total_one h,
    FiniteIdeal.support_pull] at t
  refine ⟨?_,t⟩
  change Modules.Invertible (A.pull π).ideal.asModule
  rw [f.total_one h]
  exact r.exceptional_line h

/-- Produce a full square and a log resolution on the specified open,
rather than a resolution with an unrelated final map. -/
theorem retained_log (b : History Γ h ∅ K r) (e : Γ.Generated)
    (f : r.Ends A 1 ∅) (d : Dense A.ideal.supportᶜ)
    (i : G ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (l : range i.val.base ⊆ K) :
    ∃ (P : LocRingSpC) (q : P ⟶ G), Nonempty (Square i q π) ∧
      LogResolution (extendIdeal i A.ideal) q := by
  have v := cleared_principal b e f
  obtain ⟨D,u,_⟩ := f
  have s := within_locus h u
  rw [locus_one] at s
  obtain ⟨P,q,⟨c⟩,t⟩ := retained_steps h s (b.retains.mono l)
  rw [← extend_support] at t
  have w := extend_finite i A.finite
  refine ⟨P,q,⟨c⟩,resolve_of_steps (analytic_support _ w) ?_
    (OpenRestriction.manifold c.lift (r.manifold h)) t (pull_principal c v)⟩
  rw [extend_support]
  exact dense_open i d

/-- Retain the witness of the comparison with the original run when
packaging the chart for the directed gluing theorem. -/
theorem retained_chart (b : History Γ h ∅ K r) (e : Γ.Generated)
    (f : r.Ends A 1 ∅) (d : Dense A.ideal.supportᶜ)
    (U : Opens R.space) (l : (U : Set R.space) ⊆ K) :
    ∃ C : LocalBlowups.Chart A.ideal.support, C.region = U ∧
      LogResolution (extendIdeal C.incl A.ideal) C.proj ∧ Nonempty (Square C.incl C.proj π) := by
  let i := inclusion R U
  obtain ⟨P,q,c,t⟩ := retained_log b e f d i ((OpenLift.incl_range R U).le.trans l)
  have m := t.proper
  rw [extend_support] at m
  exact ⟨⟨_,P,i,q,inferInstance,m⟩,SetLike.ext' (OpenLift.incl_range R U),t,c⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests
