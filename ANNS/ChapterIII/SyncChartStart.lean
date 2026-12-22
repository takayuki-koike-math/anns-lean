module

public import ANNS.ChapterIII.SyncChartOrder

/-! # ANNS III.2.71–72. Comparing the initial restrictions over two compact targets -/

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
    {ℬ : Bridges R P} {ℭ : Bridges S Q}
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : ι → Set S.space} {𝒞 : ι → Set G.space}
    {Γ : Comparisons R} {Δ : Comparisons S}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen
variable {p : P ⟶ R} {q₀ : Q ⟶ S} {hP : IsComplexManifold P} {hQ : IsComplexManifold Q}
    {ℬ₁ : Bridges T U} {ℭ₁ : Bridges L V}
variable {x : ChartData n R P} {y : ChartData n S Q}
    {x₁ : ChartData n T U} {y₁ : ChartData n L V}

namespace ChartData

def start (ℬ : Bridges R P) (A : FiniteIdeal R) (h : IsComplexManifold R)
    (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val]
    (c : (ℬ.above π (𝟙 P)).Covers (locus (A.pull π).ideal (n+1))) : ChartData n T P :=
  ⟨ℬ.above π (𝟙 P),A.pull π,OpenRestriction.manifold π h,c⟩

theorem related_start [LocallyRingedSpace.IsOpenImmersion π.val]
    [LocallyRingedSpace.IsOpenImmersion ρ.val] (h : IsComplexManifold R)
    (h₁ : IsComplexManifold S) (v : ChartLink ℬ ℭ A n a b) (m : Mutual a)
    (u : a.Keeps A B) (c : (ℬ.above π (𝟙 P)).Covers (locus (A.pull π).ideal (n+1)))
    (d : (ℭ.above ρ (𝟙 Q)).Covers (locus (B.pull ρ).ideal (n+1))) :
    Related (start ℬ A h π c) (start ℭ B h₁ ρ d) (a.carry π ρ) b := by
  refine ⟨m.charts π ρ,u.pull m.forward π (.chart ρ),?_⟩
  have l : ChartLink (ℬ.above π (𝟙 P)) (ℭ.above ρ (𝟙 Q)) (A.pull π)
      n (a.carry π ρ) (b.carry (𝟙 P) (𝟙 Q)) :=
    ChartLink.carry v h m.forward (.chart ρ) (AboveParts.above ℬ π (𝟙 P))
      (AboveParts.above ℭ ρ (𝟙 Q)) (Projects.chart π A (n+1))
  rw [Pairs.carry_id] at l
  intro G i j f g r w t h₀
  exact l r w t h₀

end ChartData

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
