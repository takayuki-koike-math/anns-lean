module

public import ANNS.ChapterI.OpenEuclideanForms
public import ANNS.ChapterI.SmoothFormPullback

/-! # Actual pullback on open-set de Rham complexes

Pullback is constructed from the actual Frechet derivative. It is complex
linear and commutes with the actual exterior derivatives. The inputs are
smoothness and the map's image condition, not a postulated cochain map.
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
  (U : Opens E) (W : Opens V) {p : ℕ}
  (f : E → V) (hf : ContDiffOn ℝ ∞ f U) (hm : MapsTo f U W)

def pullback : Space (F := F) W p →ₗ[ℂ] Space (F := F) U p where
  toFun η := pack U (FormPullback.pullback f (η : V → _))
    (FormPullback.pullback_smooth f η U.isOpen hf (smooth W η) hm)
  map_add' η θ := by
    apply ext_of_eqOn U
    intro x hx
    simp only [add_apply,pack_apply_mem U _ _ hx]
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  map_smul' c η := by
    apply ext_of_eqOn U
    intro x hx
    simp only [smul_apply,RingHom.id_apply,pack_apply_mem U _ _ hx]
    apply ContinuousAlternatingMap.ext
    intro v
    rfl

theorem pullback_apply (η : Space (F := F) W p) {x : E} (hx : x ∈ U) :
    pullback U W f hf hm η x=FormPullback.pullback f (η : V → _) x :=
  pack_apply_mem U _ (FormPullback.pullback_smooth f η U.isOpen hf (smooth W η) hm) hx

theorem pullback_eventuallyEq (η : Space (F := F) W p) {x : E} (hx : x ∈ U) :
    (pullback U W f hf hm η : E → _)=ᶠ[𝓝 x] FormPullback.pullback f (η : V → _) :=
  pack_eventuallyEq U _ (FormPullback.pullback_smooth f η U.isOpen hf (smooth W η) hm) hx

theorem pullback_d (η : Space (F := F) W p) :
    d U (pullback U W f hf hm η)=pullback U W f hf hm (d W η) := by
  apply ext_of_eqOn U
  intro x hx
  rw [d_apply_mem U _ hx,(pullback_eventuallyEq U W f hf hm η hx).extDeriv_eq,
    FormPullback.pullback_extDeriv f (η : V → _) (differentiableAt W η (hm hx))
      (hf.contDiffAt (U.isOpen.mem_nhds hx)),pullback_apply U W f hf hm _ hx]
  unfold FormPullback.pullback
  rw [d_apply_mem W η (hm hx)]

end ANNS.OpenEuclideanForms
