module

public import ANNS.ChapterIII.SyncSectionBlow

/-! # ANNS III.2.71–72. Transfer of complete coefficient histories with their length and centers -/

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
variable {p : Problem R} {q : Problem P} {J₀ : FiniteIdeal P} {Λ : Comparisons P} {Y₀ : Set P.space}

namespace SliceData

theorem transfers (n : ℕ) : (sectionOf n).Transfers (n+1) (factorial (n+1)) where
  chart := by
    intro R P U x p q φ _ v _ e
    exact SectionOf.chart v φ e
  blow := by
    intro R P U x p q φ F b a v z w g
    exact SectionOf.blow v b a z w g
  finish := fun v e => SectionOf.finish v e

theorem SectionOf.resolve (v : SectionOf n x p q)
    (z : Labelled P q.boundary) (g : History q.family q.manifold q.boundary q.target t)
    (e : t.Ends q.ideal (factorial (n+1)) ∅) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k) (x₁ : SliceData T U),
      Lifts rule x x₁ r t ∧ r.Ends p.ideal (n+1) ∅ ∧
        History p.family p.manifold p.boundary p.target r :=
  by
    have c : (sectionOf n).holds (R := R) (P := P) x p q := v
    exact Binding.Transfers.resolve (D := rule) (E₀ := sectionOf n)
      (R := R) (P := P) (x := x) (p := p) (q := q) (t := t) (transfers n) c z g e

end SliceData

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
