module

public import ANNS.ChapterIII.SyncOutcome

/-! # ANNS III.2.71–72. Synchronized monomial resolution over arbitrary common charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2160000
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

def stageSet {Z : Set R.space} (_ : Stage π Z) := Z

theorem ordered (hm : 0 < m) (n : ℕ) :
    ∀ {R S T L : LocRingSpC} {π : T ⟶ R} {ρ : L ⟶ S}
      {k l : ℕ} {ι σ : Type} [Finite ι] [Finite σ] {F : ι → Set R.space} {B₀ : σ → Set S.space}
      {e : ι → ℕ} {b : σ → ℕ} {w : List ι} {z : List σ} {r : Route π k} {s : Route ρ l}
      {a : Pairs R S}, Peel m F e w r → Peel m B₀ b z s →
      Boundary F → Boundary B₀ → Listing w → Listing z → a.Generated → Weighted a F e w B₀ b z →
      k+l = n → Together a r s := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R S T L π ρ k l ι σ _ _ F B₀ e b w z r s a x y h g d c p v time
    cases x with
    | done f =>
      cases y with
      | done => exact .apart trivial trivial
      | step j t u =>
        have w₁ : a.flip.Fixed _ ∅ := v.flip.off c d j.ok f
        refine Together.second (a := a) (s := .blow t) w₁
          (ih _ ?_ (.done f) u h (boundary_next g (j.ok.nonempty hm) t) d c.option
            (p.right_off t w₁.flip) (v.right p g (.blow t) w₁.flip _ m) rfl)
        omega
    | step i l q =>
      by_cases o : a.Fixed (stageSet l) ∅
      · refine Together.first (a := a) (r := .blow l) o
          (ih _ ?_ q y (boundary_next h (i.ok.nonempty hm) l) g d.option c
            (p.left_off l.over o) (v.left p h _ o _ m) rfl)
        omega
      cases y with
      | done f => exact (o (v.off d c i.ok f)).elim
      | step j t u =>
        by_cases e₁ : a.Fixed ∅ (stageSet t)
        · refine Together.second (a := a) (s := .blow t) e₁.flip
            (ih _ ?_ (.step i l q) u h (boundary_next g (j.ok.nonempty hm) t) d c.option
              (p.right_off t e₁) (v.right p g (.blow t) e₁ _ m) rfl)
          omega
        obtain ⟨w₀,f⟩ := v.centres d c i j o e₁
        refine .comp (.blow l t w₀)
          (ih _ ?_ q u (boundary_next h (i.ok.nonempty hm) l)
            (boundary_next g (j.ok.nonempty hm) t) d.option c.option
            (p.blow g.manifold l t w₀) (v.next p _ (.blow t) w₀ f) rfl)
        omega

/-- Ordered monomial resolution commutes with restriction in the sense
of a common ordered sequence, allowing missed centres on either side. -/
theorem Peel.together [Finite ι] [Finite σ] (x : Peel m F e w r) (y : Peel m B₀ b z s)
    (hm : 0 < m) (h : Boundary F) (g : Boundary B₀)
    (d : Listing w) (c : Listing z) (p : a.Generated) (v : Weighted a F e w B₀ b z) :
    Together a r s := by
  exact ordered hm _ x y h g d c p v rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
