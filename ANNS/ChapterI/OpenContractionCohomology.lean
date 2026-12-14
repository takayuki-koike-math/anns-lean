module

public import ANNS.ChapterI.OpenDeRhamHomotopy
public import ANNS.ChapterI.ConnectedOpenZeroCohomology

/-! # I.8.43: actual smooth contractions kill positive de Rham cohomology

The primitive is the integral operator constructed from the given smooth
contraction. Its endpoint identities are local on the open domain; no global
extension of the identity or constant endpoint is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace
open scoped ContDiff Topology

namespace ANNS.OpenEuclideanForms

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {U : Opens E} {W : Opens V} {p : ℕ}

theorem pullback_congr {f g : E → V} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hm : MapsTo f U W) (hn : MapsTo g U W) (he : EqOn f g U) (η : Space (F := F) W p) :
    pullback U W f hf hm η=pullback U W g hg hn η := by
  apply ext_of_eqOn U
  intro x hx
  rw [pullback_apply U W f hf hm η hx,pullback_apply U W g hg hn η hx]
  have hfg : f=ᶠ[𝓝 x] g := Filter.mem_of_superset (U.isOpen.mem_nhds hx) (fun _ hy ↦ he hy)
  unfold FormPullback.pullback
  rw [he hx,hfg.fderiv_eq]

theorem pullback_id (η : Space (F := F) U p) :
    pullback U U id contDiffOn_id (fun _ hx ↦ hx) η=η := by
  apply ext_of_eqOn U
  intro x hx
  rw [pullback_apply U U _ _ _ η hx]
  exact FormHomotopy.pullback_identity (η : E → _) x

theorem pullback_const (a : V) (ha : a ∈ W) (η : Space (F := F) W (p+1)) :
    pullback U W (fun _ ↦ a) contDiffOn_const (fun _ _ ↦ ha) η=0 := by
  apply ext_of_eqOn U
  intro x hx
  rw [pullback_apply U W _ _ _ η hx,zero_apply]
  ext v
  simp [FormPullback.pullback]

namespace OpenHomotopy

variable (H : OpenHomotopy U U) (a : E) (ha : a ∈ U)
  (h0 : EqOn (fun x ↦ H.map (0,x)) (fun _ ↦ a) U)
  (h1 : EqOn (fun x ↦ H.map (1,x)) id U)

include h1 in
theorem atTime_one (η : Space (F := F) U p) : H.atTime 1 right_mem_uIcc η=η := by
  change pullback U U _ _ _ η=η
  rw [pullback_congr (H.sliceSmooth 1 right_mem_uIcc) contDiffOn_id
    (H.sliceMapsTo 1 right_mem_uIcc) (fun _ hx ↦ hx) h1 η,pullback_id]

include ha h0 in
theorem atTime_zero (η : Space (F := F) U (p+1)) : H.atTime 0 left_mem_uIcc η=0 := by
  change pullback U U _ _ _ η=0
  rw [pullback_congr (H.sliceSmooth 0 left_mem_uIcc) contDiffOn_const
    (H.sliceMapsTo 0 left_mem_uIcc) (fun _ _ ↦ ha) h0 η,pullback_const a ha]

variable [CompleteSpace F]

include ha h0 h1 in
theorem contraction_primitive (η : Space (F := F) U (p+1)) (hc : d U η=0) :
    d U (H.primitive η)=η := by
  rw [H.d_primitive η hc,H.atTime_one h1 η,H.atTime_zero a ha h0 η,sub_zero]

include ha h0 h1 in
theorem contraction_cohomology_subsingleton : Subsingleton (PositiveCohomology (F := F) U p) := by
  have hr : (boundary (F := F) (p := p) U).range=⊤ := by
    apply top_unique
    intro η _
    refine ⟨H.primitive η.val,?_⟩
    apply Subtype.ext
    exact H.contraction_primitive a ha h0 h1 η.val η.property
  unfold PositiveCohomology
  rw [hr]
  infer_instance

end OpenHomotopy
end ANNS.OpenEuclideanForms
