module

public import ANNS.ChapterIII.SyncAxisMatch

/-! # ANNS III.2.71–72. Descending homogenized contact resolution on a finite chart space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1760000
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

theorem AxisRun.of_charts [Fintype ι] (c : Contact hP (A.pull p) n M₀)
    (b : Boundary (augmented M₀.ideal.support (inverse p ℱ))) (u : Listing w)
    (sol : P₁.AtOrder d) (hd : ∀ x, localDim P x ≤ ↑(d+1)) (hc : IsCompact F)
    (h : IsComplexManifold R) (g : Γ.Generated) (e : Γ.Keeps A) (l : Γ.Labels ℱ)
    (v : (Bridges.overMap p F).Covers (locus A.ideal (n+1) ∩ K)) :
    (axes P₁).Solves Γ h (w.map ℱ) A (n+1) K := by
  have z : Labelled P (M₀.ideal.support ∪ selected (inverse p ℱ) Finset.univ) :=
    ⟨_,inferInstance,_,b,selected_augmented _ _⟩
  obtain ⟨U,φ,k,t,j,y⟩ := ContactRun.matching c b u sol hd hc
  have m : (Bridges.overMap p F).MapsInto (covered (w.map ℱ))
      (M₀.ideal.support ∪ selected (inverse p ℱ) Finset.univ) := by
    apply Bridges.over_base
    rw [u.covered_eq,selected_inverse]
    exact subset_union_right
  obtain ⟨T,π,r,x,f,s⟩ := Descended.fixed_length (Bridges.over_aligned c b e l F)
    h z g e v m (Bridges.over_target p F K) y j.ends
  refine ⟨T,π,k,r,⟨h,f,?_⟩,s⟩
  change AxisRun P₁ n (w.map ℱ) A r
  refine ⟨P,p,hP,M₀,F,ι,inferInstance,ℱ,w,U,φ,k,t,u,rfl,c,b,?_,x⟩
  rw [List.map_map]
  exact j

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
