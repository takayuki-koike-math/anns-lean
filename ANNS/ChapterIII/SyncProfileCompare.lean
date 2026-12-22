module

public import ANNS.ChapterIII.SyncProfileClear

/-! # ANNS III.2.71–72. Comparison across different numbers of profile improvements -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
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
open Samuel MinimalAmbient ANNS.ChapterIII.ComplexTangent
open LocalCoordinates SurfaceDescent SurfaceDescent.Curve
variable {Γ : Comparisons R} {Δ : Comparisons S}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S}
    {H₀ : ℕ → ℕ} {c₀ k₀ : ℕ} {x : R.space} {y : T.space}
    {M₁ : FiniteIdeal S} {N₁ : FiniteIdeal T}
variable {b : Band A m H₀ k₀} {c : Band B m H₀ k₀}
    {ε : LocalRing T y} {E₁ F₁ : FiniteIdeal T}
variable {J₀ : FiniteIdeal R} {C₀ : FiniteIdeal T} {D₀ : FiniteIdeal L}
    {A₂ : FiniteIdeal N} {B₂ : FiniteIdeal Q}
variable {H₂ : ℕ → ℕ} {d₁ d₂ : ℕ}

theorem profile_pair (m q : ℕ) : ProfilePair m q := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro R S T L π ρ k l d₁ d₂ r s a A B C D x y g h p j e
    cases x with
    | stop u => exact .apartRev (y.detached g u p.backward (Pairs.Keeps.flip j)) trivial
    | narrow i v =>
      have w := Detached.chart a i
      refine .first w (ih _ ?_ v y (g.pull i) h (p.left w)
        (Pairs.Keeps.left j p.forward i) rfl)
      omega
    | @improve _ _ _ _ _ _ _ _ _ _ _ _ _ H₀ v r₀ =>
      cases y with
      | stop u =>
        exact .apart ((ProfileChain.improve v r₀).detached h u p.forward j) trivial
      | narrow i u =>
        have w := Detached.chart a.flip i
        refine .second w (ih _ ?_ (.improve v r₀) u g (h.pull i) (p.right w)
          (w.proper_right p.backward g h j (.chart i)) rfl)
        omega
      | @improve _ _ _ _ _ _ _ _ _ _ _ _ _ H₂ w s₀ =>
        rcases lt_trichotomy (toLex H₀) (toLex H₂) with t|t|t
        · have f := v.omitted w t p.forward j
          refine .first f (ih _ ?_ r₀ (.improve w s₀) (v.proper.space g) h (p.left f)
            (f.proper p.forward g h j v.proper) rfl)
          omega
        · obtain rfl := toLex.injective t
          have f := v.agree w p j
          refine .comp f (ih _ ?_ r₀ s₀ (v.proper.space g) (w.proper.space h)
            (p.carry g.manifold h.manifold f) (f.proper p.forward g h j v.proper w.proper) rfl)
          omega
        · have f := w.omitted v t p.backward (Pairs.Keeps.flip j)
          refine .second f (ih _ ?_ (.improve v r₀) s₀ g (w.proper.space h) (p.right f)
            (f.proper_right p.backward g h j w.proper) rfl)
          omega

theorem ProfileChain.compare (x : ProfileChain m d₁ A r C) (y : ProfileChain m d₂ B s D)
    (g : PresentationOfSize A m) (h : PresentationOfSize B m)
    (p : Mutual a) (j : a.Keeps A B) : Together a r s :=
  profile_pair m _ x y g h p j rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
