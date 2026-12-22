module

public import ANNS.ChapterIII.SyncSlice

/-! # ANNS III.2.71–72. Comparing the images of corresponding centres on two hypersurfaces -/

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

theorem common_zero [LocallyRingedSpace.IsOpenImmersion i.val]
    [LocallyRingedSpace.IsOpenImmersion j.val] (e : M.pull i = H₁.pull j) :
    ∃ (l : (M.pull i).ideal.object ⟶ M.ideal.object)
      (r : (M.pull i).ideal.object ⟶ H₁.ideal.object),
      LocallyRingedSpace.IsOpenImmersion l.val ∧ LocallyRingedSpace.IsOpenImmersion r.val ∧
      l ≫ M.ideal.inclusionMap = (M.pull i).ideal.inclusionMap ≫ i ∧
      r ≫ H₁.ideal.inclusionMap = (M.pull i).ideal.inclusionMap ≫ j := by
  obtain ⟨l,hl,v⟩ := open_slice M.ideal i
  obtain ⟨r,hr,w⟩ := open_slice_of_eq H₁ j e
  exact ⟨l,r,hl,hr,v,w⟩

namespace SliceData

theorem Related.flip (p : Related x y a b) : Related y x a.flip b.flip := by
  refine ⟨p.right,p.left,p.transport.flip,Pairs.Keeps.flip p.ideal_eq,?_⟩
  intro G J i j _ _ u v l r h k
  exact p.link u v r l k h

theorem Related.centers (p : Related x y a b) (w : b.Fixed F H) :
    a.Fixed (x.center F) (y.center H) := by
  intro G i j _ _ e
  obtain ⟨l,r,hl,hr,t,u⟩ := common_zero (p.ideal_eq e)
  let _ := comp_open l x.map
  let _ := comp_open r y.map
  rw [center,center,centerImage_preimage rfl t,centerImage_preimage (p.ideal_eq e) u]
  exact congrArg (fun V => (x.equation.pull i).ideal.inclusionMap.val.base '' V)
    (w (p.link e _ l r t u))

theorem center_empty (x : SliceData R P) : x.center ∅ = ∅ := by
  simp [center,centerImage]

theorem Related.missing (p : Related x y a b) (w : b.Fixed F ∅) :
    a.Fixed (x.center F) ∅ := by
  rw [← center_empty y]
  exact p.centers w

end SliceData

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
