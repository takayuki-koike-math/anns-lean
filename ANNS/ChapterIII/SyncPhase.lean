module

public import ANNS.ChapterIII.SyncResidualGap

/-! # ANNS III.2.71–72. Removing one residual order by a maximal-order sequence -/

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
variable {P₁ P₂ : Method}
variable {A₁ M₁ : FiniteIdeal T} {B₁ H₂ : FiniteIdeal L}
    {A₂ : FiniteIdeal R} {B₂ : FiniteIdeal S} {d₁ d₂ : ℕ} {δ₀ : Dimension.Value}

/-- One pass on the mixed ideal. Both factors and the product in the
original marking must be followed along exactly the same maps. -/
structure Phase (P₁ : Method) (α : List (Set R.space)) (M A : FiniteIdeal R) (n d : ℕ)
    (r : Route π k) (M₁ A₁ : FiniteIdeal T) : Prop where
  bound : ResidualBound (M*A) n A d
  mixed : P₁.Run α ((M*A).mix n A d) (n*d) r
  residual : r.Follow A d A₁
  factor : Factor mixed.manifold r M n d M₁
  total : r.Follow (M*A) n (M₁*A₁)

namespace Phase

theorem of_mixed (v : ResidualBound (M*A) n A (d+1))
    (x : P₁.Run α ((M*A).mix n A (d+1)) (n*(d+1)) r) (hn : 0 < n) :
    ∃ M₁ A₁, Phase P₁ α M A n (d+1) r M₁ A₁ ∧ ResidualBound (M₁*A₁) n A₁ d := by
  obtain ⟨C,A₁,p,u,w⟩ := x.ends.residual x.manifold hn
  obtain ⟨M₁,t,rfl⟩ := factor_exists v x.manifold p u
  exact ⟨M₁,A₁,⟨v,x,u,t,p⟩,w⟩

theorem higher (x : Phase P₁ α M A n d₁ r M₁ A₁) (g : a.Generated)
    (hn : 0 < n) (t : d₂ < d₁) (v : ResidualBound (H₁*B) n B d₂)
    (e : a.Keeps M H₁) (w : a.Keeps A B) : Detached a r :=
  x.mixed.higher g hn t v (e.mul w) w

theorem compare (x : Phase P₁ α M A n d r M₁ A₁)
    (z : Phase P₂ β H₁ B n d s H₂ B₁) (b : P₁.Agrees P₂) (p : Mutual a)
    (hn : 0 < n) (hd : 0 < d) (e : a.Keeps M H₁) (w : a.Keeps A B)
    (l : Rows a α β) : Together a r s :=
  b.compare x.mixed z.mixed (Nat.mul_pos hn hd) p (Pairs.Keeps.mix (e.mul w) w n d) l

end Phase

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
