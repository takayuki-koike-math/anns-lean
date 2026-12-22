module

public import ANNS.ChapterIII.SyncThrough

/-! # ANNS III.2.71–72. Controlled transforms on open factorizations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1440000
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

/-- On an open chart factoring through the original chart, the
transformed marked ideal comes from a controlled transformation there. -/
def Projects (π : T ⟶ R) (n : ℕ) (A : FiniteIdeal R) (A₁ : FiniteIdeal T) : Prop :=
  ∀ {G J : LocRingSpC} {i₁ : G ⟶ T} {i₂ : J ⟶ R} {q : G ⟶ J}
    [LocallyRingedSpace.IsOpenImmersion i₁.val] [LocallyRingedSpace.IsOpenImmersion i₂.val],
    i₁ ≫ π = q ≫ i₂ → ∃ (k : ℕ) (r : Route q k), r.Follow (A.pull i₂) n (A₁.pull i₁)

theorem Projects.chart (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val]
    (A : FiniteIdeal R) (n : ℕ) : Projects π n A (A.pull π) := by
  intro G J i₁ i₂ q hi hj e
  have hq : LocallyRingedSpace.IsOpenImmersion q.val := by
    apply open_of_comp (i := i₂)
    rw [← e]
    exact comp_open i₁ π
  rw [← FiniteIdeal.pull_comp,e,FiniteIdeal.pull_comp]
  exact ⟨_,_,Route.chart_follow _ _ q⟩

theorem Projects.blow (c : Stage π Z) (v : AlongCenter A.ideal Z n) :
    Projects π n A (A.up c v) := by
  intro G J i₁ i₂ q hi hj e
  exact ⟨1,stage_project c v e⟩

theorem Pairs.carry_id (a : Pairs R S) : a.carry (𝟙 R) (𝟙 S) = a := by
  rw [carry,left_id,right_id]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
