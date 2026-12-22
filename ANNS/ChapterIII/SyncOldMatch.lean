module

public import ANNS.ChapterIII.SyncOld

/-! # ANNS III.2.71–72. Comparison of the strict transports of original labels -/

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

theorem Detached.old_left (v : Detached a r) (e : a.Generated) (c : IsClosed Z)
    (p : a.Fixed Z W) : (a.left π).Fixed (Route.strictImage r Z) W := by
  induction r generalizing S with
  | chart i => exact p.left e i
  | @blow R T π K b =>
    have w : a.Fixed K ∅ := v
    intro G f j _ _ u
    rw [Route.strictImage,strict_missing c (w.along e u (.chart j))]
    exact p.along e u (.chart j)
  | comp r t ih it =>
    rw [← Pairs.left_comp,Route.strictImage]
    exact it v.2 (v.1.left e) (old_closed _ c) (ih v.1 e c p)

theorem Detached.old_right (v : Detached a.flip s) (e : a.flip.Generated) (d : IsClosed W)
    (p : a.Fixed Z W) : (a.right ρ).Fixed Z (Route.strictImage s W) :=
  Pairs.Fixed.flip (v.old_left e d p.flip)

theorem Together.old_label (x : Together a r s) (e : Mutual a)
    (h : IsComplexManifold R) (g : IsComplexManifold S)
    (c : IsClosed Z) (d : IsClosed W) (p : a.Fixed Z W) :
    (a.carry π ρ).Fixed (Route.strictImage r Z) (Route.strictImage s W) := by
  induction x with
  | apart v w =>
    exact w.old_right (e.left v).backward d (v.old_left e.forward c p)
  | apartRev w v =>
    exact v.old_left (e.right w).forward c (w.old_right e.backward d p)
  | blow b b' v => exact p.strict_both v e.forward _ (.blow b')
  | @comp R S T L π ρ k l a r s N Q τ θ n m t u b q ih it =>
    rw [← Pairs.carry_comp,Route.strictImage,Route.strictImage]
    exact it (e.carry h g b) (r.manifold h) (s.manifold g)
      (old_closed _ c) (old_closed _ d) (ih e h g c d p)
  | @first R S T L π ρ k l a r s N τ n t v b ih =>
    rw [Pairs.carry,← Pairs.left_comp,Route.strictImage]
    exact ih (e.left v) (r.manifold h) g (old_closed _ c) d (v.old_left e.forward c p)
  | @second R S T L π ρ k l a r s Q θ m u w b ih =>
    rw [Pairs.carry,← Pairs.right_comp,Route.strictImage]
    exact ih (e.right w) h (s.manifold g) c (old_closed _ d) (w.old_right e.backward d p)

theorem Together.old_rows (x : Together a r s) (e : Mutual a)
    (h : IsComplexManifold R) (g : IsComplexManifold S) (p : Rows a α β)
    (c : ClosedRow (R := R) α) (d : ClosedRow (R := S) β) :
    Rows (a.carry π ρ) (α.map (Route.strictImage r)) (β.map (Route.strictImage s)) :=
  p.map _ _ (old_empty _) (old_empty _) fun _ u _ v q =>
    x.old_label e h g (c.or_empty u) (d.or_empty v) q

theorem Detached.old_rows (v : Detached a r) (e : a.Generated)
    (h : ClosedRow (R := R) α) (p : Rows a α β) :
    Rows (a.left π) (α.map (Route.strictImage r)) β := by
  rw [← List.map_id (l := β)]
  exact p.map _ _ (old_empty _) rfl fun _ u _ _ q => v.old_left e (h.or_empty u) q

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
