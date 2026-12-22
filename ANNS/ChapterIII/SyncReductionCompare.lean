module

public import ANNS.ChapterIII.SyncReduction

/-! # ANNS III.2.71–72. Comparing all residual order phases with different initial bounds -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000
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

theorem reduce_by_sum (v : P₁.Agrees P₂) (hn : 0 < n) (q : ℕ) :
    ∀ {R S T L : LocRingSpC} {π : T ⟶ R} {ρ : L ⟶ S} {k l d₁ d₂ : ℕ}
      {α : List (Set R.space)} {β : List (Set S.space)}
      {M A : FiniteIdeal R} {H₁ B : FiniteIdeal S} {r : Route π k} {s : Route ρ l} {a : Pairs R S},
      ReductionRun P₁ n α M A d₁ r → ReductionRun P₂ n β H₁ B d₂ s →
      Mutual a → a.Keeps M H₁ → a.Keeps A B → Rows a α β →
      ClosedRow (R := R) α → ClosedRow (R := S) β → d₁+d₂ = q → Together a r s := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro R S T L π ρ k l d₁ d₂ α β M A H₁ B r s a x y p e w z c g o
    rcases lt_trichotomy d₁ d₂ with l₀|rfl|l₀
    · cases y with
      | last => omega
      | next t u =>
        have f := t.higher p.backward hn l₀ x.bound e.flip w.flip
        refine .second f (ih _ ?_ x u (p.right f) (f.factor_right p.forward e t.factor)
          (f.keeps_right p.forward t.mixed.manifold w t.residual)
          (f.record_right p.forward g z) c (g.recorded _) rfl)
        omega
    · cases x with
      | last _ x₀ =>
        cases y with
        | last _ y₀ => exact supported_agrees.compare x₀ y₀ hn p e z
      | next j x₀ =>
        cases y with
        | next t y₀ =>
          have f := j.compare t v p hn (Nat.succ_pos _) e w z
          have h := j.mixed.manifold
          have b := t.mixed.manifold
          refine .comp f (ih _ ?_ x₀ y₀ (p.carry h b f)
            (f.factor p.forward e j.factor t.factor)
            (f.keeps p.forward h b w j.residual t.residual)
            (f.rows p.forward b z c g) (c.recorded _) (g.recorded _) rfl)
          omega
    cases x with
    | last => omega
    | next j u =>
      have f := j.higher p.forward hn l₀ y.bound e w
      refine .first f (ih _ ?_ u y (p.left f) (f.factor_left p.forward e j.factor)
        (f.keeps_left p.forward j.mixed.manifold w j.residual)
        (f.record_left p.forward c z) (c.recorded _) g rfl)
      omega

theorem reduction_agrees (v : P₁.Agrees P₂) : (reduction P₁).Agrees (reduction P₂) := by
  constructor
  intro R S T L π ρ k l n α β A B r s a x y hn p w z
  obtain ⟨c,d₁,x₀⟩ := x.rule
  obtain ⟨g,d₂,y₀⟩ := y.rule
  exact reduce_by_sum v hn _ x₀ y₀ p (Pairs.Keeps.one a) w z c g rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
