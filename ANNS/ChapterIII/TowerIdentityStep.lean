module

public import ANNS.ChapterIII.TowerIdentityPatch

/-! # ANNS III.2.72. Extending locally finite towers by the identity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Extend
variable {b : M ⟶ R} [LocallyRingedSpace.IsOpenImmersion b.val]
  (hw : AnalyticSubset R W) (hd : Dense Wᶜ)
  (hs : W ⊆ range i.val.base) (hb : range b.val.base = Wᶜ)
  (hc : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range b.val.base)
namespace Patch
variable (D : Patch i b ρ) (E : Patch i b σ) (f : S ⟶ L) (hf : f ≫ σ = ρ)
  {Z : Set L.space}

include hw hb hc in
theorem modification (h : IsComplexSpace R) (hr : Reduced R)
    (a : Over ρ (i.val.base ⁻¹' W)) : Over D.map W :=
  D.inner.modification D.outer hc h hr hw hb a

omit [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion b.val] in
theorem support (hz : Z ⊆ σ.val.base ⁻¹' (i.val.base ⁻¹' W)) :
    E.inner.lift.val.base '' Z ⊆ E.map.val.base ⁻¹' W := by
  apply image_subset_iff.mpr
  rwa [← E.inner.compare_set]

omit [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion b.val] in
include hb in
theorem outside_range :
    range E.outer.lift.val.base = (E.map.val.base ⁻¹' W)ᶜ := by
  rw [E.outer.full,hb];rfl

omit [LocallyRingedSpace.IsOpenImmersion i.val] in
include hs hb in
theorem lift_over (k : Over E.map W)
    (hz : Z ⊆ σ.val.base ⁻¹' (i.val.base ⁻¹' W)) (a : Over f Z) :
    Over (lift hc D E f hf) (E.inner.lift.val.base '' Z) := by
  apply small_over (innerSquare hc D E f hf) (outerSquare hc D E f hf)
    k.source k.sourceReduced (analytic_preimage k.analytic _) k.dense
    (E.inner.above_support hs) (outside_range hb E) _ a
  rwa [← E.inner.compare_set]

omit [LocallyRingedSpace.IsOpenImmersion i.val] in
include hs hb in
theorem lift_stage (k : Over E.map W)
    (hz : Z ⊆ σ.val.base ⁻¹' (i.val.base ⁻¹' W)) (a : Stage f Z) :
    Stage (lift hc D E f hf) (E.inner.lift.val.base '' Z) := by
  apply small_stage (innerSquare hc D E f hf) (outerSquare hc D E f hf)
    k.source k.sourceReduced (analytic_preimage k.analytic _) k.dense
    (E.inner.above_support hs) (outside_range hb E) _ a
  rwa [← E.inner.compare_set]

end Patch
end Extend

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
