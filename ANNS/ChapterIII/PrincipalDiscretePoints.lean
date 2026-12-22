module

public import ANNS.ChapterIII.PrincipalDiscreteUnion

/-! # ANNS III.2.71–72. Centers off earlier modifications and positivity of local dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
open Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.VanishingOrder IsLocalRing ComplexTangent
open PointBlowup
open QuotientCoherence (germAt)
open scoped ENat nonZeroDivisors
variable {n m k : ℕ} {I : DefiningIdeal R} {x : R.space}
open IdentityGluing
open Crossings LocalCoordinates
variable {W Z : Set R.space} {π : T ⟶ R} {ρ : S ⟶ T}

theorem away_bij (a : Over π W) (h : Disjoint W Z) :
    BijOn π.val.base (π.val.base ⁻¹' Z) Z := by
  refine ⟨fun _ h => h,fun _ hy _ _ he => a.away.injective
    (Set.disjoint_left.mp h.symm hy) he,?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := a.onto x
  exact ⟨y,hx,rfl⟩

theorem point_dimension (h : IsComplexManifold R) (hd : Dense Wᶜ) (hx : x ∈ W) :
    ∃ n, h.chart.dimension x = n+1 := by
  cases e : h.chart.dimension x with
  | succ n => exact ⟨n,rfl⟩
  | zero =>
    obtain ⟨U,V,hu,⟨f⟩⟩ := h.chart.dimension_iff.mp e
    obtain ⟨y,hy,hz⟩ := hd.inter_open_nonempty U U.isOpen ⟨x,hu⟩
    have i := iso_open f
    have u : (⟨x,hu⟩ : U) = ⟨y,hy⟩ :=
      (embedding f.hom).injective (Subsingleton.elim (α := V) _ _)
    exact False.elim (hz ((show x = y from congrArg Subtype.val u) ▸ hx))

/-- Principalization over a chosen part of the nonunit locus. The ideal can
still need work elsewhere. -/
structure AlongSet (I : DefiningIdeal R) (π : T ⟶ R) (W : Set R.space) (n : ℕ) : Prop where
  smooth : IsComplexManifold T
  steps : Steps π W n
  modification : Over π W
  crossings : Simple T (π.val.base ⁻¹' W)
  principal : ∀ y : T.space, π.val.base y ∈ W →
    ((extendIdeal π I).atPoint y).IsPrincipal

theorem along_empty (h : IsComplexManifold R) (I : DefiningIdeal R) :
    AlongSet I (𝟙 R) ∅ 0 := by
  have a := example_2_31_i h
  have b := Components.manifold_reduced h
  exact ⟨h,Steps.identity a b _,identity_over a b,simple_empty h,fun _ hy => False.elim hy⟩

theorem along_one (h : IsComplexManifold R) (hd : Dense Wᶜ)
    (hx : x ∈ W) (a : ReducesPower (I.atPoint x) m) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), AlongSet I π {x} 1 := by
  obtain ⟨n,hp⟩ := point_dimension h hd hx
  exact ⟨_,blowdown h hp,(PointBlowup.manifold h hp).1,Steps.point h hp (mem_singleton _),
    blowdown_over h hp,simple_blowdown h hp,principal_blowdown h hp a⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
