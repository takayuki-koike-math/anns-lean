module

public import ANNS.ChapterIII.SyncSum

/-! # ANNS III.2.71–72. Agreement of the selected labels when both competitors transfer -/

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
variable {R S T L G N Q P : LocRingSpC} {n m k d l : ℕ} {ι σ : Type}
variable {π : T ⟶ R} {ρ : L ⟶ S} {τ : N ⟶ T} {θ : Q ⟶ L}
variable {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ T} {g : G ⟶ L} {q : P ⟶ G}
variable {Z K U : Set R.space} {W E V : Set S.space} {X : Set T.space} {Y : Set L.space}
variable {A M : FiniteIdeal R} {B H₁ : FiniteIdeal S} {C : FiniteIdeal T} {D : FiniteIdeal L}
variable {r : Route π k} {s : Route ρ l} {t : Route τ d} {u : Route θ m}
variable {F : ι → Set R.space} {H : ι → Set S.space}
variable {a : Pairs R S}
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {γ : List (Set T.space)} {δ : List (Set L.space)}
variable {Γ : Comparisons R} {Δ : Comparisons S}
    {h : IsComplexManifold R} {y : IsComplexManifold S}
open Threshold
variable {w : List ι} {z : List σ} {I J : Finset ι} {I₁ J₁ : Finset σ}
    {e : ι → ℕ} {b : σ → ℕ} {μ : Faces ι} {ν : Faces σ}
    {p N₀ : ℕ} {B₀ : σ → Set S.space}
variable {P₀ P₁ : ι → σ → Prop} {L₀ L₁ : ι → Prop} {R₀ R₁ : σ → Prop}

theorem Best.matching (d : Listing w) (c : Listing z)
    (f : Best μ e m w I) (g : Best ν b m z J₁)
    (t : Weave.Two P₀ L₀ R₀ I J I₁ J₁ w z) (s : ∀ i j, P₀ i j → e i = b j)
    (u : Eligible μ e m J) (v : Eligible ν b m I₁) :
    I = J ∧ I₁ = J₁ ∧ (∑ i ∈ I, e i) = ∑ j ∈ J₁, b j := by
  have k := t.first.card d c
  have l := t.second.card d c
  have x := f.size _ u
  have y := g.size _ v
  have a : I.card = J.card := by omega
  have a₁ : J₁.card = I₁.card := by omega
  have p := t.first.sum d c s
  have q := t.second.sum d c s
  have h := f.weight _ u a
  have r := g.weight _ v a₁
  have e₀ : (∑ i ∈ I, e i) = ∑ i ∈ J, e i := by omega
  have e₁ : (∑ i ∈ J₁, b i) = ∑ i ∈ I₁, b i := by omega
  have h₀ := f.order _ u a e₀
  have h₁ := g.order _ v a₁ e₁
  exact ⟨d.eq_of_bits (le_antisymm (t.ranking.1.mpr h₁) h₀),
    c.eq_of_bits (le_antisymm h₁ (t.ranking.2.mp h₀)),p.trans e₁.symm⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
