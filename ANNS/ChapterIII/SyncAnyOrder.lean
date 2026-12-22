module

public import ANNS.ChapterIII.SyncMaximal

/-! # ANNS III.2.71–72. Independence of local choices of the order bound -/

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
open Dimension
open scoped ENat

namespace Method

/-- Solve a marked ideal for which the stalks are nonzero on the
prescribed compact set. The order can be unbounded on the whole space. -/
structure AtOrder (P₁ : Method) (δ₀ : Dimension.Value) : Prop where
  solve : ∀ {R : LocRingSpC} {Γ : Comparisons R} {α : List (Set R.space)}
    {A : FiniteIdeal R} {K : Set R.space} {n : ℕ},
    Γ.Generated → ∀ q : OrderedBoundary Γ α, Γ.Keeps A →
    (∀ x, localDim R x ≤ δ₀) → IsCompact K → 0 < n → (∀ x ∈ K, A.atPoint x ≠ ⊥) →
    P₁.Solves Γ q.manifold α A n K

def anyOrder (P₁ : Method) : Method := (reduction P₁).window

theorem Agrees.anyOrder (b : P₁.Agrees P₂) : P₁.anyOrder.Agrees P₂.anyOrder :=
  (reduction_agrees b).window

theorem AtMax.anyOrder (b : P₁.AtMax δ₀) : P₁.anyOrder.AtOrder δ₀ := by
  constructor
  intro R Γ α A K n l z v hd hc hn a
  have h := z.manifold
  obtain ⟨d,hK⟩ := bounded_near h A.finite hc a
  let U : Opens R.space := ⟨_,(analytic_closed (analytic_locus h A.finite (d+1))).isOpen_compl⟩
  let i := inclusion R U
  have e : K ⊆ range i.val.base := by rw [OpenLift.incl_range]; exact hK
  have t : MaximalOrder (A.pull i).ideal d := (MaximalOrder.restrict_iff U).mpr Subset.rfl
  apply Solves.window h i l z e
  apply b.bounded (l.chart i) (z.pull l i).1 (v.pull l (.chart i)) _
    (compact_preimage_open i e hc) hn t
  intro y
  rw [← Dimension.open_eq i]
  exact hd _

end Method

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
