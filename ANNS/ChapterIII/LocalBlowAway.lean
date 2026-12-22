module

public import ANNS.ChapterIII.LocalBlowGlue
public import ANNS.ChapterIII.PairLocalImmersion

/-! # ANNS III.2.71–72. Density and the isomorphism away from the exceptional locus on an arbitrary cover -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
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

theorem Restricts.injective_off (a : Restricts π P₀) (c : Covers P₀)
    {x y : G.space} (h : π.val.base y ∉ W) (e : π.val.base x = π.val.base y) : x = y := by
  obtain ⟨k,b⟩ := c (π.val.base y)
  obtain ⟨D⟩ := a k
  obtain ⟨p,rfl⟩ := D.above (x := x) (e.symm ▸ b)
  obtain ⟨q,rfl⟩ := D.above (x := y) b
  apply congrArg D.lift.val.base
  apply (P₀ k).injective_off
  · rw [Chart.map,← D.comm]
    exact h
  rw [Chart.map,← D.comm]
  exact e

theorem Restricts.dense (a : Restricts π P₀) (c : Covers P₀) :
    Dense (π.val.base ⁻¹' Wᶜ) := by
  apply dense_iff_inter_open.mpr
  rintro V hv ⟨x,hx⟩
  obtain ⟨k,D,p,rfl⟩ := a.cover c x
  obtain ⟨q,u,v⟩ := (P₀ k).dense.inter_open_nonempty _
    (hv.preimage D.lift.val.base.hom.continuous) ⟨p,hx⟩
  exact ⟨D.lift.val.base q,u,show π.val.base (D.lift.val.base q) ∉ W by
    rw [D.point]; exact v⟩

/-- The isomorphism off W descends for an arbitrary open cover. -/
theorem Restricts.away (a : Restricts π P₀) (c : Covers P₀) (h : AnalyticSubset R W) :
    Away π W := by
  let j := inclusion G (above π h)
  refine ⟨_,j,inferInstance,OpenLift.incl_range G _,?_⟩
  apply immersion_of_local (j ≫ π)
  · intro x y e
    exact (embedding j).injective (a.injective_off c y.property e)
  intro x
  obtain ⟨k,D,y,hy⟩ := a.cover c (j.val.base x)
  let U := pre j (⟨range D.lift.val.base,D.immersion.base_open.isOpen_range⟩)
  let i := inclusion _ U
  let _ := comp_open i j
  have d : range (i ≫ j).val.base ⊆ range D.lift.val.base := by
    rintro _ ⟨z,rfl⟩
    exact z.property
  obtain ⟨u,hu,e⟩ := sub_open (i ≫ j) D.lift d
  refine ⟨_,i,inferInstance,⟨⟨x,y,hy⟩,rfl⟩,?_⟩
  rw [← Category.assoc,← e,Category.assoc,D.comm,← Category.assoc]
  have z : LocallyRingedSpace.IsOpenImmersion (u ≫ (P₀ k).proj).val := by
    apply (P₀ k).proper.away.test
    intro p
    change (P₀ k).incl.val.base ((P₀ k).proj.val.base (u.val.base p)) ∉ W
    rw [← D.point,map_comp _ _ e]
    exact (i.val.base p).property
  exact comp_open _ _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
