module

public import ANNS.ChapterIII.RelativeComposite

/-! # ANNS III.2.71–72. Tracking exceptional sets of edges and tails -/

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
namespace Extension

variable (D : Extension i ρ W) (E : Extension i φ W)

/-- The exceptional set follows the map without introducing any additional points
at the boundary of the gluing open. -/
theorem over_map {f : S ⟶ L} (hf : f ≫ φ = ρ) {A : Set L.space}
    (a : Over f A) (ha : A ⊆ φ.val.base ⁻¹' (i.val.base ⁻¹' W))
    (u : D.total ⟶ E.total) (hu : u ≫ E.proj = D.proj)
    (hd : D.patch.lift ≫ u = f ≫ E.patch.lift) :
    Over u (E.patch.lift.val.base '' A) := by
  subst ρ
  have hW := E.image_analytic ha a.analytic
  have hp : Over f (E.patch.lift.val.base ⁻¹' (E.patch.lift.val.base '' A)) := by
    rwa [preimage_image_eq _ (embedding E.patch.lift).injective]
  obtain ⟨G,τ,m,⟨F⟩⟩ := extend_modification E.patch.lift E.modification.source
    E.modification.sourceReduced hW (image_subset_range _ _) hp
  exact E.map_closed F m (E.image_subset ha) D u hu hd

theorem away_compact {K : Set R.space} {A : Set L.space}
    (ha : A ⊆ φ.val.base ⁻¹' ((i.val.base ⁻¹' W) \ (i.val.base ⁻¹' (W ∩ K)))) :
    E.patch.lift.val.base '' A ⊆ E.proj.val.base ⁻¹' (W \ K) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_preimage,E.patch.point]
  have h := ha hx
  exact ⟨h.1,fun hk => h.2 ⟨h.1,hk⟩⟩

include E in
theorem compact_locus [LocallyRingedSpace.IsOpenImmersion i.val] (K : Set R.space) (hk : IsCompact K) :
    IsCompact (i.val.base ⁻¹' (W ∩ K)) := by
  exact compact_preimage_open i (inter_subset_left.trans E.support)
    (hk.inter_left (analytic_closed E.modification.analytic))

end Extension

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
