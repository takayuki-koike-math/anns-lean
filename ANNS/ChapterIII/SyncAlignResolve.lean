module

public import ANNS.ChapterIII.SyncAlignBlow

/-! # ANNS III.2.71–72. Descent of an auxiliary history over an entire marked locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1560000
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

theorem transfers (n : ℕ) : (alignment n).Transfers (n+1) (n+1) where
  chart := by
    intro R P U x p q φ _ v _ e
    exact Aligned.chart v φ e
  blow := by
    intro R P U x p q φ F b a v z w g
    exact Aligned.blow v b a z w g
  finish := fun v e => Aligned.finish v e

theorem Aligned.resolve (v : x.Aligned d₁ d₂) (z : Labelled P d₂.boundary)
    (g : History d₂.family d₂.manifold d₂.boundary d₂.target t)
    (e : t.Ends d₂.ideal (n+1) ∅) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k) (x₁ : ChartData n T U),
      Lifts (rule n) x x₁ r t ∧ r.Ends d₁.ideal (n+1) ∅ ∧
        History d₁.family d₁.manifold d₁.boundary d₁.target r := by
  have c : (alignment n).holds (R := R) (P := P) x d₁ d₂ := v
  exact Binding.Transfers.resolve (D := rule n) (E₀ := alignment n)
    (R := R) (P := P) (x := x) (p := d₁) (q := d₂) (t := t) (transfers n) c z g e

end ChartData

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
