module

public import ANNS.ChapterI.CylinderZeroHomotopy
public import ANNS.ChapterI.OpenDeRhamHomotopy

/-! # I.8.42 in degree zero on actual open-domain de Rham complexes

The endpoint pullbacks of a closed zero-form agree as actual forms. Thus
the induced maps on H^0 agree, completing all degrees in the open-domain,
trivial-coefficient case of the homotopy theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function Set TopologicalSpace MeasureTheory
open scoped ContDiff Topology

namespace ANNS.OpenEuclideanForms.OpenHomotopy
open FormHomotopy

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] {U : Opens E} {W : Opens V} (H : OpenHomotopy U W)

theorem atTime_zero_eq (η : Space (F := F) W 0) (hc : d W η=0) :
    H.atTime 1 right_mem_uIcc η=H.atTime 0 left_mem_uIcc η := by
  apply ext_of_eqOn U
  intro x hx
  change pullback U W _ _ _ η x=pullback U W _ _ _ η x
  rw [pullback_apply U W _ _ _ η hx,pullback_apply U W _ _ _ η hx]
  have hp := FormPullback.pullback_smooth H.map (η : V → _) H.domain.isOpen H.smooth
    (OpenEuclideanForms.smooth W η) H.mapsTo
  have he := cylinder_homotopy_zero H.domain.isOpen hp H.cylinder hx
  have hz : cylinderIntegral (extDeriv (FormPullback.pullback H.map (η : V → _))) 0 1 x=0 := by
    change (∫ t in (0 : ℝ)..1,timeContraction (extDeriv (FormPullback.pullback H.map (η : V → _)) (t,x)))=0
    calc
      _ = ∫ _t in (0 : ℝ)..1,(0 : E [⋀^Fin 0]→L[ℝ] F) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have htx : (t,x) ∈ H.domain := H.cylinder ⟨ht,hx⟩
        change timeContraction (extDeriv (FormPullback.pullback H.map (η : V → _)) (t,x))=0
        rw [FormPullback.pullback_extDeriv H.map (η : V → _)
          (differentiableAt W η (H.mapsTo htx))
          (H.smooth.contDiffAt (H.domain.isOpen.mem_nhds htx))]
        simp only [FormPullback.pullback,closed_on W hc (H.mapsTo htx),Pi.zero_apply]
        change timeContraction ((ContinuousAlternatingMap.compContinuousLinearMapCLM
          (fderiv ℝ H.map (t,x))) (0 : V [⋀^Fin 1]→L[ℝ] F))=0
        simp only [map_zero]
      _ = 0 := by simp
  rw [hz,horizontal_pullback_slice H.map (η : V → _)
    ((H.smooth.contDiffAt (H.domain.isOpen.mem_nhds (H.cylinder ⟨right_mem_uIcc,hx⟩))).differentiableAt (by simp)),
    horizontal_pullback_slice H.map (η : V → _)
      ((H.smooth.contDiffAt (H.domain.isOpen.mem_nhds (H.cylinder ⟨left_mem_uIcc,hx⟩))).differentiableAt (by simp))] at he
  exact sub_eq_zero.mp he.symm

local instance : AddCommGroup (d (F := F) (p := 0) U).ker := (d (F := F) (p := 0) U).ker.addCommGroup
local instance : Module ℂ (d (F := F) (p := 0) U).ker := (d (F := F) (p := 0) U).ker.module
local instance : AddCommGroup (d (F := F) (p := 0) W).ker := (d (F := F) (p := 0) W).ker.addCommGroup
local instance : Module ℂ (d (F := F) (p := 0) W).ker := (d (F := F) (p := 0) W).ker.module

theorem zeroCohomologyPullback_eq :
    pullbackCycles (F := F) (p := 0) U W (fun x ↦ H.map (1,x))
      (H.sliceSmooth 1 right_mem_uIcc) (H.sliceMapsTo 1 right_mem_uIcc)=
    pullbackCycles U W (fun x ↦ H.map (0,x))
      (H.sliceSmooth 0 left_mem_uIcc) (H.sliceMapsTo 0 left_mem_uIcc) := by
  apply LinearMap.ext
  intro η
  apply Subtype.ext
  exact H.atTime_zero_eq η.val η.property

end ANNS.OpenEuclideanForms.OpenHomotopy
