module

public import ANNS.ChapterIII.IdentityIdealLocal

/-! # ANNS III.2.71–72. Ideal transforms in the full open square -/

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

namespace Square

variable (D : Square i ρ π)

theorem ideal (I : DefiningIdeal R) :
    extendIdeal D.lift (extendIdeal π I) = extendIdeal ρ (extendIdeal i I) := by
  rw [← extend_comp,D.comm,extend_comp]

include D in
theorem invertible (hw : AnalyticSubset R I.support) (hs : I.support ⊆ range i.val.base)
    (h : Modules.Invertible (extendIdeal ρ (extendIdeal i I)).asModule) :
    Modules.Invertible (extendIdeal π I).asModule := by
  apply invertible_of_support D.lift
  · rw [extend_support]
    exact analytic_preimage hw π
  · rw [extend_support,D.full]
    exact Set.preimage_mono hs
  · rwa [D.ideal]

theorem factor (f : L ⟶ G) (hf : range (f ≫ π).val.base ⊆ range i.val.base) :
    ∃ u : L ⟶ S, u ≫ D.lift = f := by
  have h : range f.val.base ⊆ range D.lift.val.base := by
    rw [D.full]
    rintro _ ⟨x,rfl⟩
    exact hf ⟨x,rfl⟩
  exact ⟨OpenLift.factor _ _ h,OpenLift.factor_comp _ _ h⟩

include D in
theorem universal [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : BlowsUp (extendIdeal i I) ρ) (f : L ⟶ R) (hL : IsComplexSpace L)
    (hi : Modules.Invertible (extendIdeal f I).asModule)
    (hf : range f.val.base ⊆ range i.val.base) :
    ∃! v : L ⟶ G, v ≫ π = f := by
  let u := OpenLift.factor i f hf
  have he : u ≫ i = f := OpenLift.factor_comp i f hf
  have h : Modules.Invertible (extendIdeal u (extendIdeal i I)).asModule := by
    rwa [← extend_comp,he]
  obtain ⟨w,hw,hu⟩ := a.universal u hL h
  refine ⟨w ≫ D.lift,?_,?_⟩
  · change (w ≫ D.lift) ≫ π = f
    rw [Category.assoc,D.comm,← Category.assoc,hw,he]
  · intro v hv
    obtain ⟨z,hz⟩ := D.factor v (by rw [hv]; exact hf)
    have := OpenLift.mono i
    have eq : z ≫ ρ = u := by
      apply (cancel_mono i).mp
      rw [Category.assoc,← D.comm,← Category.assoc,hz,hv,he]
    rw [← hz,hu z eq]

end Square

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
