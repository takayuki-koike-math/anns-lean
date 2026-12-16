module

public import ANNS.ChapterII.FaceNeighborhoodDeformation

/-! # ANNS II.3.117. The homotopy is relative to the whole specified set. -/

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
variable (e : X ≃ₜ realization K) (hz : ∀ x, x ∈ Z ↔ e x ∈ carrier K Δ) (U : Set X)

theorem return_fixed (p : region Δ e U) (hp : p.val ∈ Z) :
    (returnMap Δ e U hz p).val = p.val := by
  change e.symm (center Δ (atPoint Δ e U p)) = _
  rw [center_fixed _ _ ((hz p.val).mp hp)]
  exact e.symm_apply_apply _

theorem return_natural (h : U ⊆ V) (p : region Δ e U) :
    returnMap Δ e V hz (inclusion (region_mono Δ e U h) p) = returnMap Δ e U hz p := rfl

def deform (h : Z ⊆ U) :
    ContinuousMap.HomotopyRel
      ((inclusion (subset_region Δ e hz U h)).comp (returnMap Δ e U hz))
      (ContinuousMap.id _) (Subtype.val ⁻¹' Z) where
  toFun p := ⟨_,stays_region Δ e U p.2 p.1⟩
  continuous_toFun :=
    (e.symm.continuous.comp ((continuous_segment Δ).comp
      (continuous_fst.prodMk ((continuous_atPoint Δ e U).comp continuous_snd)))).subtype_mk _
  map_zero_left p := Subtype.ext (congrArg e.symm (segment_zero Δ (atPoint Δ e U p)))
  map_one_left p := Subtype.ext ((congrArg e.symm (segment_one Δ (atPoint Δ e U p))).trans
    (e.symm_apply_apply p.val))
  prop' t p hp := Subtype.ext ((congrArg e.symm
    (segment_fixed Δ t (atPoint Δ e U p) ((hz p.val).mp hp))).trans
      ((e.symm_apply_apply p.val).trans (return_fixed Δ e hz U p hp).symm))

def strong (h : Z ⊆ U) : StrongRetraction Z (region Δ e U) where
  subset := subset_region Δ e hz U h
  retract := returnMap Δ e U hz
  fixed := by
    ext z
    exact return_fixed Δ e hz U _ z.property
  deformation := deform Δ e hz U h

theorem region_idempotent : region Δ e (region Δ e U) = region Δ e U := by
  refine Subset.antisymm (region_subset _ _ _) ?_
  intro x hx
  let p : region Δ e U := ⟨x,hx⟩
  exact ⟨(atPoint Δ e U p).property,fun t ↦ stays_region Δ e U p t⟩

include hz in
theorem cofinal (ho : IsOpen U) (h : Z ⊆ U) :
    ∃ V : Opens X, (V : Set X) ⊆ U ∧ Nonempty (StrongRetraction Z V) :=
  ⟨⟨_,isOpen_region Δ e U ho⟩,region_subset _ _ _,⟨strong Δ e hz U h⟩⟩

end ANNS.ChapterII.FaceNeighborhood
