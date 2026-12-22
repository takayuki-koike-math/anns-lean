module

public import ANNS.ChapterIII.SyncPartition

/-! # ANNS III.2.71–72. Restoring a closed label disjoint from all the subsequent centers -/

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
open Dimension
open scoped ENat
variable {w : List ι} {z₀ : List σ} {γ : List (Set R.space)} {δ : List (Set S.space)}
    {Z₀ : Set R.space} {W₀ : Set S.space} {M₀ C₀ : FiniteIdeal R} {H₀ D₀ : FiniteIdeal S}
variable {Y₁ Y₂ : Set R.space} {X₀ X₁ : Set S.space}
    {r₁ : Route τ l} {s₁ : Route θ m}
    {α₁ : List (Set T.space)} {β₁ : List (Set L.space)}

theorem boundary_extra (h : IsComplexManifold R) (r : Route π k) (Z K : Set R.space) :
    r.boundary h (Z ∪ K) = π.val.base ⁻¹' Z ∪ r.boundary h K := by
  rw [Route.boundary,Route.boundary,preimage_union,union_assoc]

theorem Fits.labelled (v : Fits r h Z) (u : Labelled R Z) :
    Labelled T (r.boundary h Z) := by
  induction r with
  | chart i => rw [Route.boundary_chart]; exact u.pull i
  | blow b => rw [Route.boundary_blow]; exact u.next b v
  | comp r t ih it =>
    rw [Route.boundary_comp]
    exact it v.2 (ih v.1 u)

theorem Fits.away (v : Fits r h Z) (u : Labelled R Z) (e : Within r Y₁)
    (c : IsClosed Y₂) (d : Disjoint Y₁ Y₂) : Fits r h (Y₂ ∪ Z) := by
  induction r with
  | chart i => exact trivial
  | blow b => exact u.away v c (d.mono_left e)
  | @comp R T N π τ k l r t ih it =>
    refine ⟨ih v.1 u e.1 c d,?_⟩
    rw [boundary_extra]
    exact it v.2 (Fits.labelled v.1 u) e.2 (c.preimage π.val.base.hom.continuous)
      (disjoint_left.mpr fun _ a b => disjoint_left.mp d a b)

theorem History.away (v : History Γ h Z K r) (u : Labelled R Z)
    (f : r.Follow A n A₁) (c : IsClosed Y₁) (d : Disjoint (locus A.ideal n) Y₁) :
    History Γ h (Y₁ ∪ Z) K r :=
  ⟨v.retains,v.invariant,v.fits.away u (within_locus h f) c d⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
