module

public import ANNS.ChapterIII.SyncPhase

/-! # ANNS III.2.71–72. Actual sequences of successive residual order reductions -/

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

/-- Iterate maximal-order calls, ending with the invertible factor. -/
inductive ReductionRun (P₁ : Method) (n : ℕ) : {R T : LocRingSpC} → {π : T ⟶ R} →
    {k : ℕ} → List (Set R.space) → FiniteIdeal R → FiniteIdeal R → ℕ → Route π k → Prop
  | last {R T : LocRingSpC} {π : T ⟶ R} {k : ℕ} {α : List (Set R.space)}
      {M A : FiniteIdeal R} {r : Route π k}
      (e : ResidualBound (M*A) n A 0) (v : supported.Run α M n r) :
      ReductionRun P₁ n α M A 0 r
  | next {R T N : LocRingSpC} {π : T ⟶ R} {τ : N ⟶ T} {k l d : ℕ}
      {α : List (Set R.space)} {M A : FiniteIdeal R} {M₁ A₁ : FiniteIdeal T}
      {r : Route π k} {t : Route τ l} (x : Phase P₁ α M A n (d+1) r M₁ A₁)
      (y : ReductionRun P₁ n (record r α) M₁ A₁ d t) :
      ReductionRun P₁ n α M A (d+1) (r.comp t)

namespace ReductionRun

theorem bound (v : ReductionRun P₁ n α M A d r) : ResidualBound (M*A) n A d := by
  cases v with
  | last h _ => exact h
  | next x _ => exact x.bound

theorem ends (v : ReductionRun P₁ n α M A d r) : r.Ends (M*A) n ∅ := by
  induction v with
  | last h x => exact ends_mul_unit x.ends x.manifold h
  | next x _ ih => exact ends_comp x.total ih

end ReductionRun

/-- The initial factor is one. The chosen bound may depend on the chart. -/
def reduction (P₁ : Method) : Method where
  accepts {R _ _ _} α A n r :=
    ClosedRow (R := R) α ∧ ∃ d, ReductionRun P₁ n α 1 A d r

theorem ReductionRun.run (v : ReductionRun P₁ n α 1 A d r)
    (h : IsComplexManifold R) (c : ClosedRow (R := R) α) :
    (reduction P₁).Run α A n r :=
  ⟨h,by simpa only [one_mul] using v.ends,c,d,v⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
