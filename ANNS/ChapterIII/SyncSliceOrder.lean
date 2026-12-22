module

public import ANNS.ChapterIII.SyncSliceMove

/-! # ANNS III.2.71–72. Comparison of arbitrary finite sequences lifted from hypersurfaces -/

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

namespace SliceData

def comparison : rule.Comparison where
  link := Related
  flip x := Related.flip x
  chart := by
    intro R S T P Q U x y x₁ π φ a b _ _ p v
    obtain ⟨m,f⟩ := v
    exact Related.move p m (Detached.chart a π) f
  skip := by
    intro R S T P Q U x y x₁ π φ a b Z F c f p v u
    obtain ⟨rfl,m,t⟩ := v
    exact ⟨Related.missing p u,Related.move (r := .blow c) p m
      (Related.missing p u) t⟩
  both := by
    intro R S T L P Q U V x y x₁ y₁ π ρ φ ψ a b Z W F H c f g j p v w u
    obtain ⟨rfl,m,t⟩ := v
    obtain ⟨rfl,l,q⟩ := w
    exact ⟨Related.centers p u,Related.pair p m l
      (.blow c g (Related.centers p u)) t q⟩

theorem Related.compare (p : Related x y a b) (v : Lifts rule x x₁ r t)
    (w : Lifts rule y y₁ s u) (e : Together b t u) :
    Together a r s ∧ Related x₁ y₁ (a.carry π ρ) (b.carry φ ψ) :=
  comparison.lift e v w p

end SliceData

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
