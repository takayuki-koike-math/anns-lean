module

public import ANNS.ChapterII.FaceNeighborhoodTube

/-! # ANNS II.3.117. A strong deformation retraction in the original topological space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open ANNS.SimplicialStars OrderedCech.TopologicalComparison.Barycentric
open Set Topology Filter
open scoped Classical unitInterval
universe u v
variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} (Δ : Set (Finset ι))
    {x y : realization K} {s : Finset ι} {a b : ℝ}
variable {X : Type v} [TopologicalSpace X] {Z V : Set X}

def inclusion (h : Z ⊆ V) : C(↥Z,↥V) :=
  ⟨fun z ↦ ⟨z.val,h z.property⟩,continuous_subtypeVal.subtype_mk _⟩

structure StrongRetraction (Z V : Set X) where
  subset : Z ⊆ V
  retract : C(↥V,↥Z)
  fixed : retract.comp (inclusion subset) = ContinuousMap.id _
  deformation : ContinuousMap.HomotopyRel ((inclusion subset).comp retract)
    (ContinuousMap.id _) (Subtype.val ⁻¹' Z)

variable (e : X ≃ₜ realization K) (hz : ∀ x, x ∈ Z ↔ e x ∈ carrier K Δ) (U : Set X)

def region : Set X := e ⁻¹' tube Δ (e.symm ⁻¹' U)

theorem isOpen_region (ho : IsOpen U) : IsOpen (region Δ e U) :=
  (isOpen_tube Δ _ (ho.preimage e.symm.continuous)).preimage e.continuous

theorem region_subset : region Δ e U ⊆ U := by
  intro x hx
  have h : e.symm (e x) ∈ U := tube_subset Δ (e.symm ⁻¹' U) hx
  rwa [e.symm_apply_apply] at h

theorem region_mono (h : U ⊆ V) : region Δ e U ⊆ region Δ e V :=
  preimage_mono (tube_mono Δ _ (preimage_mono h))

include hz in
theorem subset_region (h : Z ⊆ U) : Z ⊆ region Δ e U := by
  intro x hx
  refine carrier_subset_tube Δ _ ?_ ((hz x).mp hx)
  intro y hy
  apply h
  exact (hz _).mpr (by rw [e.apply_symm_apply]; exact hy)

def atPoint (p : region Δ e U) : domain K Δ :=
  ⟨e p.val,p.property.choose⟩

theorem continuous_atPoint : Continuous (atPoint Δ e U) :=
  (e.continuous.comp continuous_subtypeVal).subtype_mk _

theorem stays_region (p : region Δ e U) (t : I) :
    e.symm (segment Δ t (atPoint Δ e U p)) ∈ region Δ e U := by
  rw [region,mem_preimage,e.apply_symm_apply]
  exact stays Δ _ _ p.property.choose_spec t

def returnMap (hz : ∀ x, x ∈ Z ↔ e x ∈ carrier K Δ) : C(↥(region Δ e U),↥Z) where
  toFun p := ⟨e.symm (center Δ (atPoint Δ e U p)),
    (hz _).mpr (by rw [e.apply_symm_apply]; exact center_mem _ _)⟩
  continuous_toFun := (e.symm.continuous.comp
    ((continuous_center Δ).comp (continuous_atPoint Δ e U))).subtype_mk _

end ANNS.ChapterII.FaceNeighborhood
