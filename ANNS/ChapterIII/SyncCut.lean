module

public import ANNS.ChapterIII.SyncSliceOrder

/-! # ANNS III.2.71–72. The comparison family induced by restriction to closed subspaces -/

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

namespace Pairs

/-- The comparison on the two zero spaces obtained by cutting down
each common ambient chart. -/
def cut (a : Pairs R S) (M : FiniteIdeal R) (H₁ : FiniteIdeal S) :
    Pairs M.ideal.object H₁.ideal.object where
  relates {J} l r :=
    ∃ (G : LocRingSpC) (i : G ⟶ R) (j : G ⟶ S) (p : J ⟶ G),
      LocallyRingedSpace.IsOpenImmersion i.val ∧ LocallyRingedSpace.IsOpenImmersion j.val ∧
      a.relates i j ∧ l ≫ M.ideal.inclusionMap = p ≫ i ∧ r ≫ H₁.ideal.inclusionMap = p ≫ j
  precomp := by
    rintro G J l r ⟨O,i,j,p,h,g,v,e,f⟩ q
    exact ⟨O,i,j,q ≫ p,h,g,v,by rw [Category.assoc,e,Category.assoc],
      by rw [Category.assoc,f,Category.assoc]⟩

theorem cut_open (w : a.Keeps M H₁) (v : (a.cut M H₁).relates l₁ l₂) :
    ∃ (G : LocRingSpC) (i : G ⟶ M.ideal.object) (j : G ⟶ H₁.ideal.object) (p : J ⟶ G),
      LocallyRingedSpace.IsOpenImmersion i.val ∧ LocallyRingedSpace.IsOpenImmersion j.val ∧
      (a.cut M H₁).relates i j ∧ l₁ = p ≫ i ∧ l₂ = p ≫ j := by
  obtain ⟨G,i,j,p,hi,hj,b,h,k⟩ := v
  obtain ⟨u,r,h₁,h₂,e,f⟩ := common_zero (w b)
  have hp : (M.pull i).ideal.Vanishes p := by
    apply (extend_matches M.ideal i p).mpr
    rw [← h]
    exact (M.ideal.kills_iff _).mp (ClosedEmbedding.kills_comp _)
  let t := (M.pull i).ideal.lift p hp
  have ht : t ≫ (M.pull i).ideal.inclusionMap = p := (M.pull i).ideal.lift_comp _ _
  refine ⟨_,u,r,t,h₁,h₂,⟨G,i,j,_,hi,hj,b,e,f⟩,?_,?_⟩
  · apply (cancel_mono M.ideal.inclusionMap).mp
    rw [Category.assoc,e,← Category.assoc,ht,h]
  apply (cancel_mono H₁.ideal.inclusionMap).mp
  rw [Category.assoc,f,← Category.assoc,ht,k]

theorem mutual_cut (w : a.Keeps M H₁) : Mutual (a.cut M H₁) := by
  constructor
  · intro J l r k v _
    exact cut_open w v
  intro J r l k v _
  obtain ⟨G,i,j,p,hi,hj,u,g,t⟩ := cut_open w (l₁ := l) (l₂ := r) v
  exact ⟨G,j,i,p,hj,hi,u,t,g⟩

end Pairs

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
