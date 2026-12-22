module

public import ANNS.ChapterIII.SyncAlignment

/-! # ANNS III.2.71–72. Descending a prescribed restriction of the auxiliary space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000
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
    {ℬ : Bridges R P} {ℭ : Bridges S Q}
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : ι → Set S.space} {𝒞 : ι → Set G.space}
    {Γ : Comparisons R} {Δ : Comparisons S}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen
variable {p : P ⟶ R} {q₀ : Q ⟶ S} {hP : IsComplexManifold P} {hQ : IsComplexManifold Q}
    {ℬ₁ : Bridges T U} {ℭ₁ : Bridges L V}
variable {x : ChartData n R P} {y : ChartData n S Q}
    {x₁ : ChartData n T U} {y₁ : ChartData n L V}
variable {d₁ : Problem R} {d₂ : Problem P} {Λ : Comparisons P}
    {Y₀ : Set P.space} {Z₀ : Set R.space}

namespace ChartData

theorem Aligned.chart (v : x.Aligned d₁ d₂) (φ : U ⟶ P)
    [LocallyRingedSpace.IsOpenImmersion φ.val] (e : d₂.target ⊆ range φ.val.base) :
    (alignment n).Realizes (n+1) x d₁ d₂ (.chart φ) (d₂.ideal.pull φ) := by
  have c := v.covers.mono
    (show locus d₁.ideal.ideal (n+1) ∩ d₁.target ⊆ _ from inter_subset_left)
  obtain ⟨T,π,hπ,hk,z⟩ := c.shrink
    (analytic_closed (analytic_locus d₁.manifold d₁.ideal.finite _)) v.target φ e
  have t : (x.charts.above π φ).Covers (locus (d₁.ideal.pull π).ideal (n+1)) := by
    rwa [FiniteIdeal.locus_pull]
  let x₁ : ChartData n T U :=
    ⟨x.charts.above π φ,d₁.ideal.pull π,OpenRestriction.manifold π d₁.manifold,t⟩
  have m : x.Move x₁ π φ := by
    refine ⟨AboveParts.above x.charts π φ,?_⟩
    rw [v.current]
    exact Projects.chart π _ _
  have f : x₁.ideal = x.ideal.pull π := by rw [v.current]
  refine ⟨T,π,0,.chart π,x₁,d₁.ideal.pull π,
    Lifts.chart (D := rule n) (π := π) (φ := φ) ⟨m,f⟩,
    ⟨History.chart π hk,rfl⟩,?_⟩
  rw [Problem.up_chart,Problem.up_chart]
  exact ⟨rfl,Comparisons.Generated.chart v.generated π,
    Comparisons.Keeps.pull v.keeps v.generated (.chart π),v.aligned.chart π φ,
    Bridges.MapsInto.above v.boundary π φ,Bridges.MapsInto.above v.target π φ⟩

end ChartData

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
