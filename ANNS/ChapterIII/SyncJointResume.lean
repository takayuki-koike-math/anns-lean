module

public import ANNS.ChapterIII.SyncJointCompare

/-! # ANNS III.2.71–72. Restoring the original boundary after the remaining resolution -/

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
variable {P₀ P₃ : Method} {d₀ : Dimension.Value}

namespace JointRun

theorem next (u : JointRun P₁ n Z (α ++ γ) A r A₁)
    (x : History Γ h (covered (Z :: (α ++ γ))) K r) (e : Γ.Generated)
    (p : OrderedBoundary Γ (Z :: (α ++ γ))) (v : OrderedAxes Γ γ A n) :
    OrderedBoundary (Γ.carry π) (α.map r.strictImage ++ record r γ) ∧
    OrderedAxes (Γ.carry π) (record r γ) A₁ n := by
  have d := x.partition (α := Z :: α) (γ := γ) e p
  exact ⟨d.1.tail,v.carry e x.tail.part u.follow⟩

theorem resume (u : JointRun P₁ n Z (α ++ γ) A r A₁)
    (x : History Γ h (covered (Z :: (α ++ γ))) K r) (e : Γ.Generated)
    (p : OrderedBoundary Γ (Z :: (α ++ γ)))
    (y : History (Γ.carry π) (r.manifold h) (covered (α.map r.strictImage ++ record r γ))
      (π.val.base ⁻¹' K) r₁) (f : r₁.Ends A₁ (n+1) ∅) :
    History Γ h (covered (Z :: (α ++ γ))) K (r.comp r₁) := by
  obtain ⟨B,t,_⟩ := f
  obtain ⟨b,g⟩ := x.partition (α := Z :: α) (γ := γ) e p
  have q : OrderedBoundary (Γ.carry π) (α.map r.strictImage ++ record r γ) := b.tail
  have z := y.away q.fixed.labelled t u.closed u.separated
  change covered (r.strictImage Z :: (α.map r.strictImage ++ record r γ)) =
    r.boundary h (covered (Z :: (α ++ γ))) at g
  rw [covered_cons] at g
  rw [g] at z
  exact x.comp z

end JointRun

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
