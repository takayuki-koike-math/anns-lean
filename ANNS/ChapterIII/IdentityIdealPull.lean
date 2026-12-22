module

public import ANNS.ChapterIII.IdentityModification
public import ANNS.ChapterIII.UniversalBlowup

/-! # ANNS III.2.71–72. Invertible defining ideals under an open immersion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
open Cartier Cartier.Pullback LocalEquation Fractions
open QuotientCoherence (germAt)
open scoped nonZeroDivisors
variable {I : DefiningIdeal R}

theorem regular_equiv {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃+* B) {a : A} (h : a ∈ A⁰) : e a ∈ B⁰ := by
  apply mem_nonZeroDivisors_iff.mpr
  constructor
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← map_mul,map_eq_zero_iff e e.injective]
    intro hf
    rw [(mem_nonZeroDivisors_iff.mp h).1 x hf,map_zero]
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← map_mul,map_eq_zero_iff e e.injective]
    intro hf
    rw [(mem_nonZeroDivisors_iff.mp h).2 x hf,map_zero]

theorem invertible_pull (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : Modules.Invertible I.asModule) : Modules.Invertible (extendIdeal i I).asModule := by
  apply invertible_iff_local.mpr
  intro y
  obtain ⟨U,hy,s,hr,hg⟩ := invertible_iff_local.mp h (i.val.base y)
  refine ⟨pre i U,hy,Pullback.read i le_rfl s,?_,?_⟩
  · intro p
    rw [germ_read]
    exact regular_equiv (openStalk i p.val) (hr ⟨_,p.property⟩)
  · intro p
    rw [germ_read,extended_stalk,hg ⟨_,p.property⟩,Ideal.map_span,Set.image_singleton]

theorem vanishing_pull (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (W : Set R.space) :
    extendIdeal i (vanishing R W) = vanishing T (i.val.base ⁻¹' W) := by
  apply DefiningIdeal.ext_stalk
  intro x
  rw [extended_stalk]
  exact AnalyticGeometry.map_open i W x

theorem unit_of_empty (h : I.support = ∅) : I = unitIdeal R := by
  apply DefiningIdeal.ext_stalk
  intro x
  rw [unit_at]
  by_contra hx
  have hmem := I.mem_support.mpr hx
  rw [h] at hmem
  exact hmem

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
