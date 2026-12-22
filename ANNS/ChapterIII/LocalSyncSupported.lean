module

public import ANNS.ChapterIII.LocalSyncMethod
public import ANNS.ChapterIII.SyncSupported

/-! # III.2.72. An existing synchronized procedure with its hypotheses made explicit -/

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

/-- The supported method is already constructed. Here it applies when
the pulled-back ideal is invertible and its support lies in a specified
finite ordered boundary on the smooth space. -/
theorem select_supported (p : Smoothing π) {α : List (Set T.space)}
    (z : OrderedBoundary (sameBase T) α)
    (a : Modules.Invertible (extendIdeal π (singularIdeal R)).asModule)
    (b : π.val.base ⁻¹' singular R ⊆ covered α) : Selected R := by
  have sub : (liftedSingular p).ideal.support ⊆ covered α := by
    change (extendIdeal π (singularIdeal R)).support ⊆ _
    rwa [extend_support,singular_support p.modification.target]
  apply select_method p (α := α) supported_agrees
  intro K hc
  exact supported_solves z (same_generated T) (same_keeps _) a sub hc (by decide)

/-- The same construction gives a global log modification of any
invertible finite ideal supported on the specified ordered boundary. -/
theorem supported_global {A : FiniteIdeal R} {α : List (Set R.space)}
    (z : OrderedBoundary (sameBase R) α)
    (a : Modules.Invertible A.ideal.asModule) (b : A.ideal.support ⊆ covered α) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogModification A.ideal π := by
  have d := (nonzero_of_invertible a).dense z.manifold A.finite
  exact log_of_methods z.manifold A d α (fun _ : Unit => Marked.Synchronization.supported)
    (fun _ _ => supported_agrees) (fun _ hc =>
      ⟨(),supported_solves z (same_generated R) (same_keeps _) a b hc (by decide)⟩)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests
