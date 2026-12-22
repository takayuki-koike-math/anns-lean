module

public import ANNS.ChapterIII.SyncChartCenters

/-! # ANNS III.2.71–72. Factoring compared projections through one common chart -/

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

/-- Factor a compared pair of projections through a single smaller
common chart. The two auxiliary presentations can be unrelated. -/
theorem through_pair (u : ℬ.Through i f) (v : ℭ.Through j g)
    (w : a.relates i j) (e : a.Generated) {k : ℕ} (t : Route j k) :
    ∃ (J : LocRingSpC) (i₂ : J ⟶ R) (j₂ : J ⟶ S) (f₂ : J ⟶ P) (g₂ : J ⟶ Q) (q : G ⟶ J),
      ℬ.part i₂ f₂ ∧ ℭ.part j₂ g₂ ∧ a.relates i₂ j₂ ∧
      i = q ≫ i₂ ∧ j = q ≫ j₂ ∧ f = q ≫ f₂ ∧ g = q ≫ g₂ := by
  obtain ⟨N,d,l,r,hd,hl,s,h₁,h₂⟩ := e w t
  rw [h₁] at u
  obtain ⟨M,m,b,q,hm,c,y,z⟩ := u.localize
  rw [h₂,y,Category.assoc] at v
  let _ := comp_open m l
  obtain ⟨O,k,b₁,p,hk,c₁,y₁,z₁⟩ := v.localize
  refine ⟨O,k ≫ m ≫ d,k ≫ m ≫ l,k ≫ b,b₁,p,ℬ.restrict c k hk,c₁,
    a.precomp (a.precomp s m) k,?_,?_,?_,z₁⟩
  · simp only [h₁,y,y₁,Category.assoc]
  · simp only [h₂,y,y₁,Category.assoc]
  rw [z,y₁,Category.assoc]

def AboveParts (ℬ : Bridges R P) (ℬ₁ : Bridges T U) (π : T ⟶ R) (φ : U ⟶ P) : Prop :=
  ∀ {G : LocRingSpC} {i : G ⟶ T} {f : G ⟶ U}, ℬ₁.part i f → ℬ.Through (i ≫ π) (f ≫ φ)

theorem AboveParts.identity (ℬ : Bridges R P) : AboveParts ℬ ℬ (𝟙 R) (𝟙 P) := by
  intro G i f t
  exact ⟨G,i,f,𝟙 _,t,by simp,by simp⟩

theorem AboveParts.above (ℬ : Bridges R P) (π : T ⟶ R) (φ : U ⟶ P) :
    AboveParts ℬ (ℬ.above π φ) π φ :=
  fun u => u.2.2

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
