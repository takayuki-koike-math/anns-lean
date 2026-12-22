module

public import ANNS.ChapterIII.SyncChartData

/-! # ANNS III.2.71–72. Descending the order of centers through distinct covering presentations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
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

namespace ChartData

def comparison (n : ℕ) : (rule n).Comparison where
  link := Related
  flip x := Related.flip x
  chart := by
    intro R S T P Q U x y x₁ π φ a b _ _ p v
    obtain ⟨m,f⟩ := v
    exact Related.move p m (Detached.chart a π) f
  skip := by
    intro R S T P Q U x y x₁ π φ a b Z F c f p v u
    obtain ⟨z,m,t⟩ := v
    have h : a.Fixed Z ∅ := Related.centers p z (CenterOn.empty _ _ _) u
    exact ⟨h,Related.move (r := .blow c) p m h t⟩
  both := by
    intro R S T L P Q U V x y x₁ y₁ π ρ φ ψ a b Z W F H c f g j p v w u
    obtain ⟨z,m,t⟩ := v
    obtain ⟨d,l,q⟩ := w
    have h : a.Fixed Z W := Related.centers p z d u
    exact ⟨h,Related.pair p m l (.blow c g h) t q⟩

theorem Related.compare (p : Related x y a b) (v : Lifts (rule n) x x₁ r t)
    (w : Lifts (rule n) y y₁ s u) (e : Together b t u) :
    Together a r s ∧ Related x₁ y₁ (a.carry π ρ) (b.carry φ ψ) :=
  (comparison n).lift e v w p

end ChartData

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
