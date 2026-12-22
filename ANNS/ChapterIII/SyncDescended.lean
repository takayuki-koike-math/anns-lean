module

public import ANNS.ChapterIII.SyncChartStart

/-! # ANNS III.2.71–72. Comparing the full descended histories including their initial restrictions -/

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

/-- Allow the two compact targets to require different initial
restrictions before descending their actual auxiliary histories. -/
inductive Descended (ℬ : Bridges R P) (A : FiniteIdeal R) (n : ℕ) (t : Route φ d) :
    {T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} → Route π k → Prop
  | make {T N : LocRingSpC} {π : T ⟶ R} {τ : N ⟶ T} {k : ℕ}
      [LocallyRingedSpace.IsOpenImmersion π.val] (h : IsComplexManifold R)
      (c : (ℬ.above π (𝟙 P)).Covers (locus (A.pull π).ideal (n+1)))
      {r : Route τ k} {x₁ : ChartData n N U}
      (v : Lifts (ChartData.rule n) (ChartData.start ℬ A h π c) x₁ r t) :
      Descended ℬ A n t ((Route.chart π).comp r)

theorem Descended.compare (v : Descended ℬ A n t r) (w : Descended ℭ B n u s)
    (p : ChartLink ℬ ℭ A n a b) (m : Mutual a) (e : a.Keeps A B)
    (f : Together b t u) : Together a r s := by
  cases v with
  | make h c x =>
    cases w with
    | make g d y =>
      have z := ChartData.related_start h g p m e c d
      exact .comp (.charts a _ _) (z.compare x y f).1

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
