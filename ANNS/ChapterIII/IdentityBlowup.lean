module

public import ANNS.ChapterIII.IdentityAwaySquare

/-! # ANNS III.2.71–72. The blow-up property descends along the extension -/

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
variable (D : Square i ρ π) [LocallyRingedSpace.IsOpenImmersion i.val]

include D in
theorem lift_on (a : BlowsUp (extendIdeal i I) ρ) (f : L ⟶ R) (hL : IsComplexSpace L)
    (hi : Modules.Invertible (extendIdeal f I).asModule)
    (u : C ⟶ L) [LocallyRingedSpace.IsOpenImmersion u.val]
    (hu : ∀ x : C.space, f.val.base (u.val.base x) ∈ range i.val.base) :
    ∃! v : C ⟶ G, v ≫ π = u ≫ f := by
  apply D.universal a _ (space_out u hL)
  · rw [extend_comp]
    exact invertible_pull u hi
  · rintro _ ⟨x,rfl⟩
    exact hu x

include D in
theorem universal_pair {M : LocRingSpC} {σ : M ⟶ L} (E : Square b σ π)
    [LocallyRingedSpace.IsOpenImmersion b.val]
    (hc : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range b.val.base)
    (a : BlowsUp (extendIdeal i I) ρ) (d : BlowsUp (extendIdeal b I) σ)
    (f : C ⟶ R) (k : IsComplexSpace C) (hi : Modules.Invertible (extendIdeal f I).asModule) :
    ∃! g : C ⟶ G, g ≫ π = f := by
  let u := inclusion C (overlap f i)
  let v := inclusion C (overlap f b)
  apply lift_cover π f u v (inverse_cover f i b hc)
  · exact D.lift_on a f k hi u (fun x => x.property)
  · exact E.lift_on d f k hi v (fun x => x.property)
  · intro N w hw
    have := comp_open w u
    rw [← Category.assoc]
    exact D.lift_on a f k hi _ (fun x => (w.val.base x).property)

include D in
theorem blowsUp (a : Over π I.support) (hs : I.support ⊆ range i.val.base)
    (d : BlowsUp (extendIdeal i I) ρ) : BlowsUp I π := by
  obtain ⟨B⟩ := off_square a
  exact ⟨a.source,a.target,D.invertible a.analytic hs d.invertible,
    fun f k hf => D.universal_pair B (cover_complement i a.analytic hs) d
      (id_off a.target a.analytic subset_rfl) f k hf⟩
end Square

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
