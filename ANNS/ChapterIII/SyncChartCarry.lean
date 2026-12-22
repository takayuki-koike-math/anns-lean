module

public import ANNS.ChapterIII.SyncProjects

/-! # ANNS III.2.71–72. Transporting the correspondence across controlled transformations -/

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

theorem ChartLink.carry (v : ChartLink ℬ ℭ A n a b) (h : IsComplexManifold R)
    (e : a.Generated) (s : Route ρ l)
    (u : AboveParts ℬ ℬ₁ π φ) (w : AboveParts ℭ ℭ₁ ρ ψ)
    (t : Projects π (n+1) A A₁) :
    ChartLink ℬ₁ ℭ₁ A₁ n (a.carry π ρ) (b.carry φ ψ) := by
  intro G i j f g d c m h₁
  let _ := ℬ₁.first d
  let _ := ℭ₁.first c
  obtain ⟨J,i₂,j₂,f₂,g₂,q,d₂,c₂,y,l₁,_,l₂,l₃⟩ :=
    through_pair (u d) (w c) m e (s.comp (.chart j))
  let _ := ℬ.first d₂
  obtain ⟨k,r,z⟩ := t l₁
  exact (v d₂ c₂ y (OpenRestriction.manifold i₂ h)).lift z l₂ l₃

theorem ChartLink.left (v : ChartLink ℬ ℭ A n a b) (h : IsComplexManifold R)
    (e : a.Generated) (u : AboveParts ℬ ℬ₁ π φ)
    (t : Projects π (n+1) A A₁) :
    ChartLink ℬ₁ ℭ A₁ n (a.left π) (b.left φ) := by
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 S : S ⟶ S).val := iso_open (Iso.refl S)
  have l : ChartLink ℬ₁ ℭ A₁ n (a.carry π (𝟙 S)) (b.carry φ (𝟙 Q)) :=
    ChartLink.carry v h e (.chart (𝟙 S)) u (AboveParts.identity ℭ) t
  rwa [Pairs.carry,Pairs.right_id,Pairs.carry,Pairs.right_id] at l

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
