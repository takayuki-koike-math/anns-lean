module

public import ANNS.ChapterIII.IdentityLocalTower

/-! # ANNS III.2.71–72. Identity extensions as objects over a fixed base -/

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
variable {M N : LocRingSpC} {φ : L ⟶ T} {ψ : C ⟶ T}

/-- An extension over a fixed base and exceptional set. -/
structure Extension (i : T ⟶ R) (ρ : S ⟶ T) (W : Set R.space) where
  total : LocRingSpC
  proj : total ⟶ R
  modification : Over proj W
  patch : Square i ρ proj
  support : W ⊆ range i.val.base

theorem extension_exists (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hw : AnalyticSubset R W)
    (hs : W ⊆ range i.val.base) (a : Over ρ (i.val.base ⁻¹' W)) :
    Nonempty (Extension i ρ W) := by
  obtain ⟨G,π,m,⟨D⟩⟩ := extend_modification i h hr hw hs a
  exact ⟨⟨G,π,m,D,hs⟩⟩

namespace Square

theorem unique_off (B : Square b (𝟙 L) π)
    [LocallyRingedSpace.IsOpenImmersion b.val] {p q : C ⟶ G}
    (e : p ≫ π = q ≫ π) (h : range (p ≫ π).val.base ⊆ range b.val.base) : p = q := by
  obtain ⟨r,rfl⟩ := B.factor p h
  obtain ⟨s,rfl⟩ := B.factor q (by rw [← e]; exact h)
  have := OpenLift.mono b
  rw [Category.assoc,Category.assoc,B.on_id] at e
  rw [(cancel_mono b).mp e]

end Square

namespace Extension

variable (D : Extension i ρ W)

abbrev outsideMap := inclusion R (outside D.modification.analytic)

def off : Square D.outsideMap (𝟙 _) D.proj := (off_square D.modification).some

theorem cover (x : D.total.space) :
    x ∈ range D.patch.lift.val.base ∨ x ∈ range D.off.lift.val.base :=
  D.patch.cover D.off (cover_complement i D.modification.analytic D.support) x

theorem ext_map (E : Extension i φ W) {p q : D.total ⟶ E.total}
    (hp : p ≫ E.proj = D.proj) (hq : q ≫ E.proj = D.proj)
    (he : D.patch.lift ≫ p = D.patch.lift ≫ q) : p = q := by
  refine hom_ext _ _ D.cover he ?_
  apply E.off.unique_off
  · rw [Category.assoc,Category.assoc,hp,hq]
  · rw [Category.assoc,hp,D.off.on_id]

end Extension

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
