module

public import ANNS.ChapterIII.SyncSeparate

/-! # ANNS III.2.71–72. Agreement through all label separations with different numbers of old labels -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1980000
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

theorem separate_by_sum (g : P₁.Agrees P₂) (f : P₀.Agrees P₃) (n q : ℕ) :
    ∀ {R S T L : LocRingSpC} {π : T ⟶ R} {ρ : L ⟶ S} {k l : ℕ}
      {α γ : List (Set R.space)} {β δ : List (Set S.space)}
      {A : FiniteIdeal R} {B : FiniteIdeal S} {r : Route π k} {s : Route ρ l} {a : Pairs R S},
      SeparateRun P₁ P₀ n α γ A r → SeparateRun P₂ P₃ n β δ B s → Mutual a →
      a.Keeps A B → Rows a α β → Rows a γ δ → α.length + β.length = q → Together a r s := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro R S T L π ρ k l α γ β δ A B r s a x y p e v w o
    cases v with
    | nil =>
      cases x with
      | done u =>
        cases y with
        | done t => exact f.compare u t (Nat.succ_pos _) p e w
    | both b v =>
      cases x with
      | next c u x₁ =>
        cases y with
        | next d t y₁ =>
          have z := u.compare t g p b e (v.append w)
          have h := u.manifold
          have j := t.manifold
          refine .comp z (ih _ ?_ x₁ y₁ (p.carry h j z)
            (z.keeps p.forward h j e u.follow t.follow)
            (z.old_rows p h j v (closed_append.mp c).1 (closed_append.mp d).1)
            (z.rows p.forward j w (closed_append.mp c).2 (closed_append.mp d).2) rfl)
          simp only [List.length_cons,List.length_map] at o ⊢
          omega
    | left b v =>
      cases x with
      | next c u x₁ =>
        have z := u.detached p.forward b
        refine .first z (ih _ ?_ x₁ y (p.left z) (z.keeps_left p.forward u.manifold e u.follow)
          (z.old_rows p.forward (closed_append.mp c).1 v)
          (z.record_left p.forward (closed_append.mp c).2 w) rfl)
        simp only [List.length_cons,List.length_map] at o ⊢
        omega
    | right b v =>
      cases y with
      | next d t y₁ =>
        have z := t.detached p.backward b.flip
        refine .second z (ih _ ?_ x y₁ (p.right z) (z.keeps_right p.forward t.manifold e t.follow)
          (z.old_rows p.backward (closed_append.mp d).1 v.flip).flip
          (z.record_right p.forward (closed_append.mp d).2 w) rfl)
        simp only [List.length_cons,List.length_map] at o ⊢
        omega

theorem separate_agrees (g : P₁.Agrees P₂) (f : P₀.Agrees P₃) :
    (separate P₁ P₀).Agrees (separate P₂ P₃) := by
  constructor
  intro R S T L π ρ k l m α β A B r s a x y _ p e z
  exact separate_by_sum g f (m-1) _ x.rule y.rule p e z .nil rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
