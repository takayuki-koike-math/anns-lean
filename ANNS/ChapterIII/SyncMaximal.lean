module

public import ANNS.ChapterIII.SyncReductionCompare
public import ANNS.ChapterIII.MarkedInvariantMarkMaximal

/-! # ANNS III.2.71–72. Existence in the successive residual order reductions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1740000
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
open Dimension
open scoped ENat

namespace Method

/-- Solvability of maximal-order problems up to a given ambient dimension. -/
structure AtMax (P₁ : Method) (δ₀ : Dimension.Value) : Prop where
  solve : ∀ {R : LocRingSpC} {Γ : Comparisons R} {α : List (Set R.space)}
    {A : FiniteIdeal R} {K : Set R.space} {n : ℕ},
    Γ.Generated → ∀ q : OrderedBoundary Γ α, Γ.Keeps A →
    (∀ x, localDim R x ≤ δ₀) → IsCompact K → 0 < n → MaximalOrder A.ideal n →
    P₁.Solves Γ q.manifold α A n K

theorem AtMax.residual (b : P₁.AtMax δ₀) (l : Γ.Generated) (z : OrderedBoundary Γ α)
    (v : Γ.Keeps M) (w : Γ.Keeps A) (hd : ∀ x, localDim R x ≤ δ₀)
    (hc : IsCompact K) (hn : 0 < n) (a : ResidualBound (M*A) n A d)
    (p : Modules.Invertible M.ideal.asModule) (s : M.ideal.support ⊆ covered α) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k),
      ReductionRun P₁ n α M A d r ∧ History Γ z.manifold (covered α) K r := by
  induction d generalizing R with
  | zero =>
    obtain ⟨T,π,k,r,u,t⟩ := supported_solves z l v p s hc hn
    exact ⟨T,π,k,r,.last a u,t⟩
  | succ d ih =>
    have hm := Nat.succ_pos d
    obtain ⟨T,π,k,r,u,t⟩ := b.solve l z (Comparisons.Keeps.mix (v.mul w) w n (d+1))
      hd hc (Nat.mul_pos hn hm) (a.maximal z.manifold hn hm)
    obtain ⟨M₁,A₁,x,y⟩ := Phase.of_mixed a u hn
    obtain ⟨g,e⟩ := t.boundary l z
    have f : M₁.ideal.support ⊆ covered (record r α) := by
      rw [e]
      exact x.factor.support s
    obtain ⟨N,τ,j,r₁,q,t₁⟩ := ih (t.generated l) g
      (x.factor.invariant t.invariant l v) (t.keeps l w x.residual)
      (t.bound hd) (t.compact hc) y (x.factor.invertible p) f
    exact ⟨N,τ ≫ π,k+j,r.comp r₁,.next x q,t.join l z t₁⟩

theorem AtMax.bounded (b : P₁.AtMax δ₀) (l : Γ.Generated) (z : OrderedBoundary Γ α)
    (v : Γ.Keeps A) (hd : ∀ x, localDim R x ≤ δ₀)
    (hc : IsCompact K) (hn : 0 < n) (a : MaximalOrder A.ideal d) :
    (reduction P₁).Solves Γ z.manifold α A n K := by
  obtain ⟨T,π,k,r,u,t⟩ := b.residual l z (Comparisons.Keeps.one Γ) v hd hc hn
    (ResidualBound.start a _ _) (FiniteIdeal.one_invertible R)
    (by rw [FiniteIdeal.support_one]; exact empty_subset _)
  exact ⟨T,π,k,r,u.run z.manifold z.closed,t⟩

end Method

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
