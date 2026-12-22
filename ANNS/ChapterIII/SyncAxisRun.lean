module

public import ANNS.ChapterIII.SyncDescendLength

/-! # ANNS III.2.71–72. Local contact presentations give comparable histories -/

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
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : σ → Set S.space} {𝒞 : ι → Set G.space}
    {Γ : Comparisons R} {Δ : Comparisons S}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen
variable {p : P ⟶ R} {q₀ : Q ⟶ S} {hP : IsComplexManifold P} {hQ : IsComplexManifold Q}
    {ℬ₁ : Bridges T U} {ℭ₁ : Bridges L V}
variable {P₁ P₂ : Method} {α : List (Set R.space)} {β : List (Set S.space)}
    {w : List ι} {z : List σ} {Λ : Comparisons P}
open Dimension
open scoped ENat

/-- The local equations are allowed to vary with the chosen finite
cover of the compact target. The comparison uses the original ordered
boundary and the two actual descents. -/
def AxisRun (P₁ : Method) (n : ℕ) (α : List (Set R.space)) (A : FiniteIdeal R)
    (r : Route π k) : Prop :=
  ∃ (P : LocRingSpC) (p : P ⟶ R) (hP : IsComplexManifold P) (M₀ : FiniteIdeal P)
    (F : Set P.space) (ι : Type) (_ : Fintype ι) (ℱ : ι → Set R.space) (w : List ι)
    (U : LocRingSpC) (φ : U ⟶ P) (d : ℕ) (t : Route φ d),
    Listing w ∧ w.map ℱ = α ∧ Contact hP (A.pull p) n M₀ ∧
    Boundary (augmented M₀.ideal.support (inverse p ℱ)) ∧
    ContactRun P₁ n (α.map (preimage p.val.base)) M₀ ((A.pull p).homogenize hP n) t ∧
    Descended (Bridges.overMap p F) A n t r

theorem AxisRun.compare (x : AxisRun P₁ n α A r) (y : AxisRun P₂ n β B s)
    (v : P₁.Agrees P₂) (m : Mutual a) (e : a.Keeps A B) (z : Rows a α β) :
    Together a r s := by
  obtain ⟨P,p,hP,M₀,F,ι,i,ℱ,w,U,φ,d,t,l,a₁,c,b₁,t₁,d₁⟩ := x
  obtain ⟨Q,q,hQ,N₀,H,σ,j,ℋ,w₁,V,ψ,k,u,g,a₂,c₁,b₂,t₂,d₂⟩ := y
  obtain ⟨κ,q₁,G,J,h,f₁,f₂,y₀,e₀,z₀,r₀⟩ :=
    z.common_match a₁ a₂ l g b₁ b₂ ((A.pull p).homogenize hP n) ((B.pull q).homogenize hQ n)
  exact d₁.compare d₂ (ChartLink.over c c₁ f₁ f₂ e h F H) m e (t₁.compare t₂ v y₀ z₀ e₀ r₀)

def axes (P₁ : Method) : Method where
  accepts α A n r := AxisRun P₁ (n-1) α A r

theorem axes_agree (v : P₁.Agrees P₂) : (axes P₁).Agrees (axes P₂) := by
  constructor
  intro R S T L π ρ k l m α β A B r s a x y _ p e z
  exact AxisRun.compare (n := m-1) x.rule y.rule v p e z

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
