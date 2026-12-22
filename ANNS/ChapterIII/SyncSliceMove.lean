module

public import ANNS.ChapterIII.SyncSliceCenters

/-! # ANNS III.2.71–72. Transport of the two hypersurfaces along the actual histories -/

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

theorem Related.move (p : Related x y a b) (v : x.OverMap x₁ π φ)
    (t : Detached a r) (u : r.Follow x.equation 1 x₁.equation) :
    Related x₁ y (a.left π) (b.left φ) := by
  refine ⟨r.manifold p.left,p.right,p.transport.left t,
    t.keeps_left p.transport.forward p.left p.ideal_eq u,?_⟩
  obtain ⟨i₁,c₁,g₁⟩ := v
  intro G J i j _ _ e l q z h k
  obtain ⟨O,f,g,d,_,_,w,e₁,e₂⟩ := p.transport.forward e (.chart j)
  change b.relates ((q ≫ x₁.map) ≫ φ) (z ≫ y.map)
  rw [Category.assoc,g₁,← Category.assoc]
  apply p.link w (l ≫ d)
  · rw [Category.assoc,c₁,← Category.assoc,h,Category.assoc,e₁,Category.assoc]
  · rw [k,e₂,Category.assoc]

theorem Related.pair (p : Related x y a b) (v : x.OverMap x₁ π φ)
    (w : y.OverMap y₁ ρ ψ) (t : Together a r s)
    (u : r.Follow x.equation 1 x₁.equation) (u₁ : s.Follow y.equation 1 y₁.equation) :
    Related x₁ y₁ (a.carry π ρ) (b.carry φ ψ) := by
  refine ⟨r.manifold p.left,s.manifold p.right,p.transport.carry p.left p.right t,
    t.keeps p.transport.forward p.left p.right p.ideal_eq u u₁,?_⟩
  obtain ⟨i₁,c₁,g₁⟩ := v
  obtain ⟨i₂,c₂,g₂⟩ := w
  intro G J i j _ _ e l q z h k
  obtain ⟨O,f,g,d,_,_,m,e₁,e₂⟩ := p.transport.forward e (s.comp (.chart j))
  change b.relates ((q ≫ x₁.map) ≫ φ) ((z ≫ y₁.map) ≫ ψ)
  rw [Category.assoc,Category.assoc,g₁,g₂,← Category.assoc,← Category.assoc]
  apply p.link m (l ≫ d)
  · rw [Category.assoc,c₁,← Category.assoc,h,Category.assoc,e₁,Category.assoc]
  · rw [Category.assoc,c₂,← Category.assoc,k,Category.assoc,e₂,Category.assoc]

end SliceData

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
