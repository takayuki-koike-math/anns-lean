module

public import ANNS.ChapterIII.LocalBlowTest

/-! # ANNS III.2.71–72. Gluing to a proper surjection with prescribed full inverse images -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1285000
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
attribute [local instance] Chart.opened
variable {C D E : Chart W} {P₀ : ι → Chart W}

/-- Being a full inverse image on each chart. -/
def Restricts (π : G ⟶ R) (P : ι → Chart W) : Prop :=
  ∀ k, Nonempty (Square (P k).incl (P k).proj π)

def Covers (P : ι → Chart W) : Prop :=
  ∀ x : R.space, ∃ k, x ∈ (P k).region

theorem Compatible.glue (a : Compatible P₀) (h : IsComplexSpace R) (c : Covers P₀) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), IsComplexSpace G ∧ Reduced G ∧
      IsProperMap π.val.base ∧ Restricts π P₀ := by
  let P := a.piece
  have hv : LimitGluing.Covers P := c
  have d : ∀ j, (P j).Proper := fun j _ => (P₀ j).compact
  refine ⟨LimitGluing.total P,LimitGluing.projection P,LimitGluing.complex P h hv,
    LimitGluing.reduced P (fun j => (P₀ j).proper.sourceReduced),
    LimitGluing.proper P h hv d,?_⟩
  intro k
  exact ⟨⟨LimitGluing.enter P k,LimitGluing.enter_open P k,LimitGluing.enter_proj P k,
    LimitGluing.enter_range P k⟩⟩

theorem Restricts.cover (a : Restricts π P₀) (c : Covers P₀) (x : G.space) :
    ∃ (k : ι) (D : Square (P₀ k).incl (P₀ k).proj π) (y : (P₀ k).top.space),
      D.lift.val.base y = x := by
  obtain ⟨k,l⟩ := c (π.val.base x)
  obtain ⟨D⟩ := a k
  exact ⟨k,D,D.above l⟩

theorem Restricts.onto (a : Restricts π P₀) (c : Covers P₀) :
    Function.Surjective π.val.base := by
  intro x
  obtain ⟨k,h⟩ := c x
  obtain ⟨D⟩ := a k
  obtain ⟨y,rfl⟩ := (P₀ k).range_map.ge h
  exact ⟨D.lift.val.base y,D.point y⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
