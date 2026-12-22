module

public import ANNS.ChapterIII.SyncProperStrict

/-! # ANNS III.2.71–72. Strict transforms on paired charts, including skipped centers -/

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

theorem paired_strict (u : StrictData M A J₀) (v : StrictData M₁ B H₁)
    (e : a.Keeps M M₁) (f : a.Keeps J₀ H₁) : a.Keeps A B := by
  intro G i j _ _ t
  have x := u.chart i
  rw [e t,f t] at x
  exact strict_eq x (v.chart j)

theorem Together.proper (p : Together a r s) (e : a.Generated)
    (g : PresentationOfSize A m) (h : PresentationOfSize B n)
    (w : a.Keeps A B) (v : ProperPath r A C) (u : ProperPath s B D) :
    (a.carry π ρ).Keeps C D :=
  paired_strict (v.data g) (u.data h) (Pairs.Keeps.pull w e π s)
    (p.product e g.manifold h.manifold)

theorem Detached.proper (p : Detached a r) (e : a.Generated)
    (g : PresentationOfSize A m) (h : PresentationOfSize B n)
    (w : a.Keeps A B) (v : ProperPath r A C) :
    (a.left π).Keeps C B :=
  paired_strict (v.data g) (StrictData.start h.reduced)
    (Pairs.Keeps.left w e π) (p.product_left e g.manifold)

theorem ProperPath.unique (g : PresentationOfSize A m)
    (v : ProperPath r A C) (w : ProperPath r A C₀) : C = C₀ :=
  strict_eq (v.data g) (w.data g)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
