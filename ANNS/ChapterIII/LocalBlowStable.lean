module

public import ANNS.ChapterIII.LocalBlowDirected
public import ANNS.ChapterIII.LocalBlowAny

/-! # ANNS III.2.71–72. Stable restriction squares and inclusions between successive opens -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000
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

/-- On any open disjoint from the prescribed support the identity
can be used as the actual full inverse image. -/
theorem identity_off [hi : LocallyRingedSpace.IsOpenImmersion i.val]
    (a : Over π W) (v : ∀ x, i.val.base x ∉ W) :
    Nonempty (Square i (𝟙 T) π) := by
  let j := inclusion R (outside a.analytic)
  obtain ⟨b,hb,e⟩ := sub_open i j (by
    rw [OpenLift.incl_range]
    rintro _ ⟨x,rfl⟩
    exact v x)
  have D : Square b (𝟙 T) (𝟙 _) := ⟨b,hb,by simp,by rfl⟩
  have t := nested (off_square a).some D
  rw [e] at t
  exact ⟨t⟩

/-- A fixed restriction of the current map remains valid if all the
changes take place outside its base open. -/
theorem stable_square [LocallyRingedSpace.IsOpenImmersion i.val] (D : Square i ρ π)
    (a : Over ψ X) (u : ∀ x ∈ X, π.val.base x ∉ range i.val.base) :
    Nonempty (Square i ρ (ψ ≫ π)) := by
  obtain ⟨E⟩ := identity_off (i := D.lift) a (by
    intro x h
    exact u _ h (D.full.le (mem_range_self x)))
  have t := D.compose E
  rw [Category.id_comp] at t
  exact ⟨t⟩

/-- Two nested restrictions of the same map compare on their whole
common open. -/
theorem included_of_squares (p : Square C.incl C.proj π) (q : Square D.incl D.proj π)
    (v : C.region ≤ D.region) : C.Included D := by
  obtain ⟨f,hf,e⟩ := sub_open p.lift q.lift (by
    rw [p.full,q.full]
    exact preimage_mono v)
  have b : f ≫ D.map = C.map := by
    rw [Chart.map,← q.comm,← Category.assoc,e,p.comm]
    rfl
  refine ⟨f,hf,b,?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    rw [mem_preimage,map_comp _ _ b]
    exact C.inside x
  intro hy
  have v' : π.val.base (q.lift.val.base y) ∈ C.region := by
    rw [q.point]
    exact hy
  obtain ⟨x,r⟩ := p.above v'
  exact ⟨x,(embedding q.lift).injective ((map_comp _ _ e x).trans r)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
