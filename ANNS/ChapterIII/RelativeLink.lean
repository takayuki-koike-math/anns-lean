module

public import ANNS.ChapterIII.RelativeStage

/-! # ANNS III.2.71–72. Choosing each extension compatibly with its predecessor -/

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
/-- Data for extending every level of a tower in the same ambient space. -/
structure Ambient (i : T ⟶ R) (W : Set R.space) : Prop where
  space : IsComplexSpace R
  reduced : Reduced R
  analytic : AnalyticSubset R W
  dense : Dense Wᶜ
  support : W ⊆ range i.val.base
  regular : SmoothOff R W

structure Link (E : Extension i φ W) (ρ : S ⟶ T) (f : S ⟶ L) where
  top : Extension i ρ W
  arrow : top.total ⟶ E.total
  stage : Edge arrow (E.proj.val.base ⁻¹' W)
  comp : arrow ≫ E.proj = top.proj
  local_eq : top.patch.lift ≫ arrow = f ≫ E.patch.lift

theorem link_exists (E : Extension i φ W) (ho : SmoothOff R W) {f : S ⟶ L}
    (hf : f ≫ φ = ρ) (s : Edge f (φ.val.base ⁻¹' (i.val.base ⁻¹' W))) :
    Nonempty (Link E ρ f) := by
  subst ρ
  have ht := E.modification
  have ha := analytic_preimage ht.analytic E.proj
  have he := E.patch.compare_set W
  obtain ⟨G,π,m,⟨F⟩⟩ := extend_edge s E.patch.lift ht.source ht.sourceReduced ha
    (E.patch.above_support E.support) (smooth_preimage ht ho) he.le
  exact ⟨⟨E.join F (m.modification ha ht.dense) subset_rfl,π,m,rfl,F.comm⟩⟩

namespace Ambient

variable (H : Ambient i W) [LocallyRingedSpace.IsOpenImmersion i.val]

def start (a : Over ρ ∅) : Extension i ρ W where
  total := R
  proj := 𝟙 R
  modification := (identity_over H.space H.reduced).enlarge H.analytic H.dense (empty_subset _)
  patch := (Square.over_id i a).some
  support := H.support

def total (a : Over ρ (i.val.base ⁻¹' W)) : Extension i ρ W :=
  (extension_exists i H.space H.reduced H.analytic H.support a).some

end Ambient

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
