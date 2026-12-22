module

public import ANNS.ChapterIII.PairCoverDescent

/-! # ANNS III.2.71–72. A full open square over the base -/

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

/-- The map on the source is an isomorphism onto the full preimage of the open base. -/
structure Square (i : T ⟶ R) (ρ : S ⟶ T) (π : G ⟶ R) where
  lift : S ⟶ G
  immersion : LocallyRingedSpace.IsOpenImmersion lift.val
  comm : lift ≫ π = ρ ≫ i
  full : range lift.val.base = π.val.base ⁻¹' range i.val.base

namespace Square

variable (D : Square i ρ π)

theorem point (x : S.space) : π.val.base (D.lift.val.base x) =
    i.val.base (ρ.val.base x) := map_comp _ _ D.comm x

theorem above {x : G.space} (h : π.val.base x ∈ range i.val.base) :
    ∃ y, D.lift.val.base y = x := D.full.ge h

theorem preimage (K : Set R.space) :
    D.lift.val.base '' (ρ.val.base ⁻¹' (i.val.base ⁻¹' K)) =
      π.val.base ⁻¹' (range i.val.base ∩ K) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change π.val.base (D.lift.val.base y) ∈ range i.val.base ∩ K
    rw [D.point]
    exact ⟨⟨_,rfl⟩,hy⟩
  · rintro ⟨h,hk⟩
    obtain ⟨y,rfl⟩ := D.above h
    rw [D.point] at hk
    exact ⟨y,hk,rfl⟩

theorem cover (B : Square b (𝟙 L) π)
    (h : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range b.val.base)
    (y : G.space) : y ∈ range D.lift.val.base ∨ y ∈ range B.lift.val.base := by
  rw [D.full,B.full]
  exact h (π.val.base y)

theorem on_id (B : Square b (𝟙 L) π) : B.lift ≫ π = b :=
  B.comm.trans (Category.id_comp b)

end Square

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
