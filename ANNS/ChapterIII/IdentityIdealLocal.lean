module

public import ANNS.ChapterIII.IdentityIdealPull

/-! # ANNS III.2.71–72. Transport of regular generators across an open chart -/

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

theorem generator_from_open (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : Modules.Invertible (extendIdeal i I).asModule) (x : T.space) :
    ∃ U : Opens R.space, i.val.base x ∈ U ∧ ∃ s : Sections R.space U,
      Regular R s ∧ Generates I s := by
  obtain ⟨U,hx,s,hr,hg⟩ := invertible_iff_local.mp h x
  refine ⟨imageOpen i U,⟨x,hx,rfl⟩,LocRingSpC.extend i U s,?_,?_⟩
  · rintro ⟨_,y,hy,rfl⟩
    have hreg := hr ⟨y,hy⟩
    rw [← extend_germ i s hy] at hreg
    have z := regular_equiv (openStalk i y).symm hreg
    rw [RingEquiv.symm_apply_apply] at z
    exact z
  · rintro ⟨_,y,hy,rfl⟩
    have eq := hg ⟨y,hy⟩
    rw [extended_stalk] at eq
    have inj : Function.Injective (Ideal.map (Pullback.sharp i y)) :=
      Function.LeftInverse.injective (g := Ideal.comap (Pullback.sharp i y))
        fun J => J.comap_map_of_bijective _ (openStalk i y).bijective
    apply inj
    rw [Ideal.map_span,Set.image_singleton]
    exact eq.trans (congrArg (fun u : LocalRing T y => Ideal.span {u})
      (extend_germ i s hy).symm)

theorem invertible_cover (i : T ⟶ R) (b : L ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion b.val]
    (hc : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range b.val.base)
    (hi : Modules.Invertible (extendIdeal i I).asModule)
    (hb : Modules.Invertible (extendIdeal b I).asModule) :
    Modules.Invertible I.asModule := by
  apply invertible_iff_local.mpr
  intro x
  rcases hc x with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact generator_from_open i hi x
  · exact generator_from_open b hb x

/-- An open chart containing the whole nonunit locus suffices. -/
theorem invertible_of_support (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (hw : AnalyticSubset R I.support) (hi : I.support ⊆ range i.val.base)
    (hp : Modules.Invertible (extendIdeal i I).asModule) :
    Modules.Invertible I.asModule := by
  refine invertible_cover i _ (cover_complement i hw hi) hp ?_
  have he : (extendIdeal (inclusion R (outside hw)) I).support = ∅ := by
    rw [extend_support]
    exact Set.eq_empty_iff_forall_notMem.mpr fun y => y.property
  rw [unit_of_empty he]
  exact unit_invertible _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
