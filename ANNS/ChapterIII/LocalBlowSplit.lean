module

public import ANNS.ChapterIII.LocalBlowSeparate

/-! # ANNS III.2.71–72. Pulling disjoint neighborhoods with compact traces back along proper maps -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1390000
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
open ANNS.ChapterIII.Coherence
open StrictBlowup RegularCenter

attribute [local instance] Parallel.Family.open_enter
variable {F : Parallel.Family ι R}

theorem DisjointPatches.pull (a : DisjointPatches F W) (h : IsComplexSpace R)
    (p : IsProperMap π.val.base) :
    ∃ H : Parallel.Family ι G, DisjointPatches H (π.val.base ⁻¹' W) := by
  have v (i : ι) : ∃ (T : LocRingSpC) (ρ : T ⟶ F.obj i),
      Nonempty (Square (F.proj i) ρ π) := by
    let _ := a.opened i
    exact inverse_image _ _
  choose T ρ r using v
  let D (i : ι) := (r i).some
  refine ⟨⟨T,fun i => (D i).lift⟩,fun i => (D i).immersion,?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,y,k⟩ := a.covers _ hx
    exact ⟨j,(D j).above ⟨y,k⟩⟩
  · intro i j x y e
    exact a.apart i j _ _ (((D i).point x).symm.trans
      ((congrArg π.val.base e).trans ((D j).point y)))
  intro i
  let _ := a.opened i
  change IsCompact ((D i).lift.val.base ⁻¹' (π.val.base ⁻¹' W))
  rw [← (D i).compare_set]
  exact (OpenRestriction.proper (D i) h p).isCompact_preimage (a.compact i)

/-- The specified analytic locus can be split into compact pieces by
countably many disjoint opens. -/
def Split (R : LocRingSpC) (W : Set R.space) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (F : Parallel.Family ι R), DisjointPatches F W

theorem Split.pull (a : Split R W) (h : IsComplexSpace R)
    (p : IsProperMap π.val.base) : Split G (π.val.base ⁻¹' W) := by
  obtain ⟨ι,t,F,b⟩ := a
  exact ⟨ι,t,b.pull h p⟩

theorem Split.prepare (a : Split R W)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W) (d : Dense Wᶜ)
    (z : AnalyticSubset R Z) (s : SmoothOutside R Z W) (b : Z ⊆ closure (Z \ W)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), ModificationByCenters π W ∧
      Smooth G (strict π W Z) := by
  obtain ⟨ι,t,F,m⟩ := a
  exact m.strict_smoothing h hr w d z s b

theorem Split.finish (a : Split R W)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W) (d : Dense Wᶜ)
    (u : singular R ⊆ W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), ModificationByCenters π W ∧ IsComplexManifold G := by
  obtain ⟨ι,t,F,m⟩ := a
  exact m.smoothing h hr w d u

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
