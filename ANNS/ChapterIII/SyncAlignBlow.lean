module

public import ANNS.ChapterIII.SyncAlignChart

/-! # ANNS III.2.71–72. Descending a prescribed auxiliary blowup and the transformed problem -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1950000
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

theorem Aligned.blow (v : x.Aligned d₁ d₂) (b : Stage φ F)
    (a : AlongCenter d₂.ideal.ideal F (n+1)) (z : Labelled P d₂.boundary)
    (w : Respects P d₂.boundary F) (p : d₂.family.Fixed F) :
    (alignment n).Realizes (n+1) x d₁ d₂ (.blow b) (d₂.ideal.up b a) := by
  have h := d₁.manifold
  have g := d₂.manifold
  obtain ⟨l,f,o,k,T,π,c⟩ := v.aligned.descend h g v.keeps z v.covers v.boundary b a w p
  have t := v.covers.transform l h c b k
  let x₁ : ChartData n T U :=
    ⟨x.charts.above π φ,d₁.ideal.up c k,RegularCenter.manifold h c,t⟩
  have d : CenterOn x.charts x.ideal n (x.charts.transfer F) F := by
    rw [v.current]
    exact ⟨(centre_iff h d₁.ideal.finite c.smooth).mp k,fun r => l.preimage r⟩
  have m : x.Move x₁ π φ := by
    refine ⟨AboveParts.above x.charts π φ,?_⟩
    rw [v.current]
    exact Projects.blow c k
  have y : (Route.blow c).Follow x.ideal (n+1) x₁.ideal := by
    rw [v.current]
    exact Route.blow_follow c k
  refine ⟨T,π,1,.blow c,x₁,d₁.ideal.up c k,Lifts.blow (D := rule n) (c := c) (f := b)
    ⟨d,m,y⟩,⟨History.blow c f o,Route.blow_follow c k⟩,?_⟩
  rw [Problem.up_blow,Problem.up_blow]
  exact ⟨rfl,Comparisons.Generated.blow v.generated h c f,
    Comparisons.Keeps.up v.keeps v.generated h c f k,
    v.aligned.blow h g v.generated l c b k a,
    Bridges.MapsInto.above (Bridges.MapsInto.union v.boundary l.maps) π φ,
    Bridges.MapsInto.above v.target π φ⟩

end ChartData

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
