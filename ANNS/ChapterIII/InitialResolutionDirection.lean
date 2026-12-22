module

public import ANNS.ChapterIII.ResolutionPrefixLocal

/-! # ANNS III.2.71–72. One blow-up over a center detected by the initial forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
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
open OpenRestriction
variable {x : R.space} {K : Set R.space}
open PointBlowup PointPrincipal
open IsLocalRing
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X} {J : DefiningIdeal M.object}
variable [T2Space X] [SecondCountableTopology X]

theorem along_full (c : Center M p n) (a : FullInitial c J m) :
    AlongSet J c.morphism {p} 1 := by
  refine ⟨c.manifold,Steps.chart c (mem_singleton _),point_over c,simple_fiber c,?_⟩
  intro y hy
  rw [exceptional_stalk c a y hy]
  obtain ⟨z,hz⟩ := (Submodule.isPrincipal_iff _).mp (fiber_generator c y)
  change (vanishing c.atlas.object c.divisor).atPoint y = Ideal.span {z} at hz
  rw [hz,Ideal.span_singleton_pow]
  exact ⟨⟨_,rfl⟩⟩

/-- A chart around x can be chosen separately at each point. -/
def InitialAt (I : DefiningIdeal R) (x : R.space) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
    (M : Atlas X) (i : M.object ⟶ R) (p : X) (n m : ℕ) (c : Center M p n),
      LocallyRingedSpace.IsOpenImmersion i.val ∧ i.val.base p = x ∧
        FullInitial c (extendIdeal i I) m

theorem initial_at (j : M.object ⟶ R) [LocallyRingedSpace.IsOpenImmersion j.val]
    (c : Center M p n) (a : FullInitial c (extendIdeal j I) m) :
    InitialAt I (j.val.base p) :=
  ⟨X,inferInstance,inferInstance,inferInstance,M,j,p,n,m,c,inferInstance,rfl,a⟩

theorem initial_of_powers (j : M.object ⟶ R) [LocallyRingedSpace.IsOpenImmersion j.val]
    (c : Center M p n)
    (ha : (extendIdeal j I).atPoint p ≤ maximalIdeal (LocalRing M.object p) ^ m)
    (hb : ∀ l, coordinate c l ^ m ∈ (extendIdeal j I).atPoint p) :
    InitialAt I (j.val.base p) :=
  initial_at j c (full_of_powers c ha hb)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
