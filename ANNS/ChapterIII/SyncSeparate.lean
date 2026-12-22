module

public import ANNS.ChapterIII.SyncJointResume

/-! # ANNS III.2.71–72. Processing all the original boundary labels in order -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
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
variable {M A C : FiniteIdeal R} {B D H₁ : FiniteIdeal S}
    {M₁ A₁ C₁ : FiniteIdeal T} {B₁ D₁ H₂ : FiniteIdeal L}
    {i : G ⟶ R} {j : G ⟶ S} {l₁ : J ⟶ M.ideal.object} {l₂ : J ⟶ H₁.ideal.object}
    {f : M.ideal.object ⟶ P} {g : H₁.ideal.object ⟶ Q}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S}
variable {x : SliceData R P} {y : SliceData S Q}
    {x₁ : SliceData T U} {y₁ : SliceData L V}
attribute [local instance] SliceData.immersion
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : σ → Set S.space}
    {Γ : Comparisons R} {Δ : Comparisons S} {P₁ P₂ : Method}
open Nat (factorial factorial_pos)
open Dimension
open scoped ENat
variable {w : List ι} {z₀ : List σ} {γ : List (Set R.space)} {δ : List (Set S.space)}
    {Z₀ : Set R.space} {W₀ : Set S.space} {M₀ C₀ : FiniteIdeal R} {H₀ D₀ : FiniteIdeal S}
variable {Y₁ Y₂ : Set R.space} {X₀ X₁ : Set S.space}
    {r₁ : Route τ l} {s₁ : Route θ m}
    {α₁ : List (Set T.space)} {β₁ : List (Set L.space)}
variable {P₀ P₃ : Method} {d₀ : Dimension.Value}

/-- The two lists are the old components still to be processed, then
the active labels introduced during the preceding separation steps. -/
inductive SeparateRun (P₁ P₀ : Method) (n : ℕ) : {R T : LocRingSpC} → {π : T ⟶ R} →
    {k : ℕ} → List (Set R.space) → List (Set R.space) → FiniteIdeal R → Route π k → Prop
  | done {R T : LocRingSpC} {π : T ⟶ R} {k : ℕ} {γ : List (Set R.space)}
      {A : FiniteIdeal R} {r : Route π k} (v : P₀.Run γ A (n+1) r) :
      SeparateRun P₁ P₀ n [] γ A r
  | next {R T N : LocRingSpC} {π : T ⟶ R} {τ : N ⟶ T} {k l : ℕ}
      {Z : Set R.space} {α γ : List (Set R.space)} {A : FiniteIdeal R} {A₁ : FiniteIdeal T}
      {r : Route π k} {t : Route τ l}
      (c : ClosedRow (R := R) (α ++ γ))
      (x : JointRun P₁ n Z (α ++ γ) A r A₁)
      (y : SeparateRun P₁ P₀ n (α.map r.strictImage) (record r γ) A₁ t) :
      SeparateRun P₁ P₀ n (Z :: α) γ A (r.comp t)

theorem SeparateRun.ends (v : SeparateRun P₁ P₀ n α γ A r) : r.Ends A (n+1) ∅ := by
  induction v with
  | done u => exact u.ends
  | next _ x _ ih => exact ends_comp x.follow ih

def separate (P₁ P₀ : Method) : Method where
  accepts α A m r := SeparateRun P₁ P₀ (m-1) α [] A r

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
