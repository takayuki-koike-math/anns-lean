module

public import ANNS.ChapterIII.SyncPrincipalChart

/-! # ANNS III.2.71–72. Principalization with simple normal crossings without a global dimension bound -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R S T L P Q U V N O X Y G J : LocRingSpC} {n m k l d e : ℕ}
variable {π : T ⟶ R} {ρ : L ⟶ S} {φ : U ⟶ P} {ψ : V ⟶ Q}
variable {τ : N ⟶ T} {θ : O ⟶ L} {ξ : X ⟶ U} {η : Y ⟶ V}
variable {Z K : Set R.space} {W E : Set S.space} {F : Set P.space} {H : Set Q.space}
variable {r : Route π k} {s : Route ρ l} {t : Route φ d} {u : Route ψ m}
variable {a : Pairs R S} {b : Pairs P Q}
variable {A M C : FiniteIdeal R} {B H₁ D : FiniteIdeal S}
    {A₁ : FiniteIdeal T} {B₁ : FiniteIdeal L} {P₀ M₀ : FiniteIdeal P} {Q₀ N₀ : FiniteIdeal Q}
    {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ P} {g : G ⟶ Q}
    {i₁ : G ⟶ T} {j₁ : G ⟶ L} {f₁ : G ⟶ U} {g₁ : G ⟶ V}
    {i₂ : J ⟶ R} {j₂ : J ⟶ S} {f₂ : J ⟶ P} {g₂ : J ⟶ Q}
    {q : G ⟶ J} {j₃ : R ⟶ P} {j₄ : R ⟶ Q} {r₃ : T ⟶ U} {r₄ : T ⟶ V}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S} {x₀ : R.space}
variable {Γ : Comparisons R} {Δ : Comparisons S}
open LocalBlowups MinimalAmbient CompactPart
attribute [local instance] SharedOpen.lOpen SharedOpen.rOpen
variable {w : SharedOpen R S} {z : SharedOpen P Q}
    {r₁ : Route τ d} {s₁ : Route θ e} {t₁ : Route ξ k} {u₁ : Route η l}
attribute [local instance] LocalBlowups.Chart.opened
variable {C₀ D₀ : LocalBlowups.Chart Z} {σ : L ⟶ R}
    {A₀ : DefiningIdeal R} {c₀ d₀ : Compacts R.space}
    {P₁ : Compacts R.space → LocRingSpC} {f₀ : ∀ c, P₁ c ⟶ R}
    {M₁ : Compacts R.space → LocalBlowups.Chart Z}

theorem principal_charts (h : IsComplexManifold R) (u : Dense A.ideal.supportᶜ) :
    ∃ M : Compacts R.space → LocalBlowups.Chart A.ideal.support,
      Compatible M ∧ Covers M ∧
      (∀ c, ((M c).region : Set R.space) = interior (c : Set R.space)) ∧
      ∀ c, LogResolution (extendIdeal (M c).incl A.ideal) (M c).proj := by
  choose T π k r v using fun c : Compacts R.space => PrincipalRun.build h c.isCompact u
  choose M e t g using fun c => (v c).piece u
  have b {i j : Compacts R.space} (w : i ≤ j) : (M i).Included (M j) :=
    principal_included (v i) (v j) (t i).some (t j).some (e i) (e j) w
  refine ⟨M,fun i j => ⟨i ⊔ j,b le_sup_left,b le_sup_right⟩,?_,e,g⟩
  let _ := remark_2_30 (example_2_31_i h)
  intro x
  obtain ⟨C,hC,t⟩ := exists_compact_mem_nhds (show R.space from x)
  exact ⟨⟨C,hC⟩,(e _).ge (mem_interior_iff_mem_nhds.mpr t)⟩

theorem principal_atlas (h : IsComplexManifold R) (u : Dense A.ideal.supportᶜ) :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (M : Compacts R.space → LocalBlowups.Chart A.ideal.support),
      LogModification A.ideal π ∧ Restricts π M ∧ Compatible M ∧ Covers M ∧
      (∀ c, ((M c).region : Set R.space) = interior (c : Set R.space)) ∧
      ∀ c, LogResolution (extendIdeal (M c).incl A.ideal) (M c).proj := by
  obtain ⟨M,a,c,r,g⟩ := principal_charts h u
  obtain ⟨G,π,t,d⟩ := a.log (example_2_31_i h) (Components.manifold_reduced h) c
    (principal_analytic h A) (smooth_off h _) rfl (fun i => from_log (g i))
  exact ⟨G,π,M,t,d,a,c,r,g⟩

theorem principalize (h : IsComplexManifold R) (u : Dense A.ideal.supportᶜ) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogModification A.ideal π := by
  obtain ⟨G,π,_,a,_⟩ := principal_atlas h u
  exact ⟨G,π,a⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
