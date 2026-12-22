module

public import ANNS.ChapterIII.SyncDescended

/-! # ANNS III.2.71–72. Terminal criterion under a covering chart system -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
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

/-- Descent conditions for an actual auxiliary problem on P and the
ambient problem on R. All current marked points are covered. -/
structure Aligned (x : ChartData n R P) (p : Problem R) (q : Problem P) : Prop where
  current : x.ideal = p.ideal
  generated : p.family.Generated
  keeps : p.family.Keeps p.ideal
  aligned : x.charts.Aligned p.family q.family p.ideal q.ideal n
  boundary : x.charts.MapsInto p.boundary q.boundary
  target : x.charts.MapsInto p.target q.target

def alignment (n : ℕ) : Binding (rule n) where
  holds := Aligned

namespace Aligned

theorem covers (v : x.Aligned d₁ d₂) : x.charts.Covers (locus d₁.ideal.ideal (n+1)) := by
  rw [← v.current]
  exact x.covers

theorem finish (v : x.Aligned d₁ d₂) (e : locus d₂.ideal.ideal (n+1) = ∅) :
    locus d₁.ideal.ideal (n+1) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨J,i,f,r,t,rfl⟩ := v.covers _ hy
  have w : t ∈ f.val.base ⁻¹' locus d₂.ideal.ideal (n+1) := (v.aligned.loci r).le hy
  rw [e,preimage_empty] at w
  exact w

end Aligned
end ChartData

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
