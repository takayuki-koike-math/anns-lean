module

public import ANNS.ChapterIII.InitialResolutionSupport

/-! # ANNS III.2.71–72. The initial form hypothesis forces the center to be isolated -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification IdentityGluing
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings
variable {I : DefiningIdeal R}
open LocalEquation
open Reduction
variable {α : Type} {F : Finset α} {P : α → Set R.space} {r : α → ℕ}
    {snc inv : Prop}
open OpenRestriction Separated
variable {x : R.space} {K : Set R.space}
open PointBlowup PointPrincipal
open IsLocalRing
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X} {J : DefiningIdeal M.object}
variable [T2Space X] [SecondCountableTopology X]

theorem full_isolated (c : Center M p n) (a : FullInitial c J m)
    (hp : p ∈ J.support) : ∃ U, IsOpen U ∧ U ∩ J.support = {p} := by
  have g := point_over c
  apply isolate_of_fiber hp g.onto g.proper.isClosedMap
  intro y hy
  have h := support_near g.source (simple_fiber c).1.1.2.1 y
    (exceptional_stalk c a y hy).ge
  rw [extend_support] at h
  exact h

theorem isolate_image (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    {y : T.space} (v : ∃ V, IsOpen V ∧ V ∩ (extendIdeal i I).support = {y}) :
    ∃ U, IsOpen U ∧ U ∩ I.support = {i.val.base y} := by
  obtain ⟨V,hv,h⟩ := v
  rw [extend_support] at h
  refine ⟨_,(embedding i).isOpenMap V hv,?_⟩
  rw [← image_inter_preimage,h,image_singleton]

theorem InitialAt.isolated (a : InitialAt I x) (hx : x ∈ I.support) :
    ∃ U, IsOpen U ∧ U ∩ I.support = {x} := by
  obtain ⟨X,u,hx',k,M,j,p,n,m,c,hj,rfl,d⟩ := a
  apply isolate_image j (y := p)
  exact full_isolated c d (by rw [extend_support]; exact hx)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
