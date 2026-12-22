module

public import ANNS.ChapterIII.SyncAxisRun

/-! # ANNS III.2.71–72. Actual contact histories for the homogenized ideal and augmented boundary -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1420000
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

theorem ContactRun.matching [Fintype ι] (c : Contact h A n M)
    (u : Boundary (augmented M.ideal.support ℱ)) (l : Listing w)
    (sol : P₁.AtOrder d) (hd : ∀ x, localDim R x ≤ ↑(d+1)) (hc : IsCompact K) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k),
      ContactRun P₁ n (w.map ℱ) M (A.homogenize h n) r ∧
      History (Comparisons.matching (A.homogenize h n) (augmented M.ideal.support ℱ))
        h (M.ideal.support ∪ selected ℱ Finset.univ) K r := by
  let B := A.homogenize h n
  let F := augmented M.ideal.support ℱ
  let Δ := Comparisons.matching B F
  have e : Δ.Labels F := Comparisons.labels_matching B F
  have p : Δ.Fixed M.ideal.support := e none
  have m : Δ.Keeps M := Comparisons.Keeps.of_support p h c.toSimpleEquation
  obtain ⟨T,π,k,r,x,y⟩ := ContactRun.of_listing c.homogenized.contact u l sol hd hc
    (Comparisons.generated_matching B F) m (Comparisons.keeps_matching B F) (fun i => e (some i))
  rw [l.covered_eq] at y
  exact ⟨T,π,k,r,x,y⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
