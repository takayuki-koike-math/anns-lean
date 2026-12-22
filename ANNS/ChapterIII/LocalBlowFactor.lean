module

public import ANNS.ChapterIII.ResolutionTowerSingular
public import ANNS.ChapterIII.ResolutionOpenLog
public import ANNS.ChapterIII.ParallelResolve

/-! # ANNS III.2.71–72. Finite factorizations of a single map over compact parts of the exceptional set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel

/-- A common bound over the given part of the exceptional set. Each
factorization belongs to the *same* prescribed morphism, restricted using
an arbitrary full open square. -/
def Bound (π : G ⟶ R) (W K : Set R.space) (n : ℕ) : Prop :=
  ∀ {T S : LocRingSpC} {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
    {ρ : S ⟶ T}, Square i ρ π → range i.val.base ∩ W ⊆ K →
      ∃ m ≤ n, Steps ρ (i.val.base ⁻¹' W) m

/-- Only the number of stages over each compact part is bounded.
There is no requirement of an ordering of all stages by natural numbers. -/
def Factored (π : G ⟶ R) (W : Set R.space) : Prop :=
  ∀ K : Set R.space, IsCompact K → ∃ n, Bound π W K n

structure ModificationByCenters (π : G ⟶ R) (W : Set R.space) : Prop where
  modification : Over π W
  factored : Factored π W

structure Smoothing (π : G ⟶ R) : Prop extends ModificationByCenters π (singular R) where
  smooth : IsComplexManifold G

structure Desingularization (π : G ⟶ R) : Prop extends Smoothing π where
  normal : Simple G (π.val.base ⁻¹' singular R)

theorem of_tower (t : Tower π W) : Factored π W := by
  intro K hk
  obtain ⟨n,a⟩ := (Levels.uniform_bound t K hk).exists
  exact ⟨n,fun D e => (a D e).2.2⟩

theorem of_steps (a : Over π W) (s : Steps π W n) : Factored π W :=
  fun _ _ => ⟨n,fun D _ => steps_on_square D a s⟩

theorem of_resolved (b : Resolved R) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Desingularization π := by
  obtain ⟨G,π,g,a,_,c,t,_⟩ := b
  exact ⟨G,π,⟨⟨⟨a,of_tower t⟩,g⟩,c⟩⟩

theorem of_finite (b : FiniteResolution R) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Desingularization π := by
  obtain ⟨G,π,g,a,_,c,⟨n,s⟩,_⟩ := b
  exact ⟨G,π,⟨⟨⟨a,of_steps a s⟩,g⟩,c⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
