module

public import ANNS.ChapterI.FiniteFormModel
public import ANNS.ChapterI.ExteriorPairingSeparation

/-! # The exterior pairing as an injective finite-coordinate dual kernel

The genuine complementary form is recovered by the inverse continuous linear
model equivalence. Its wedge pairing is a continuous linear dual kernel, with
proved injectivity and preservation of local L1 regularity.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open Set Function MeasureTheory

namespace ANNS.ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [FiniteDimensional ℝ E] [FiniteDimensional ℂ F]
    (b : Module.Basis (ι ⊕ κ) ℝ E)

def finiteModelKernel : Form E F ι →L[ℂ]
    ((Fin (Module.finrank ℂ (Form E (F →L[ℂ] ℂ) κ)) → ℂ) →L[ℂ] ℂ) where
  toFun α := (coefficient b α).comp
    (formModelEquiv (E := E) (F := F →L[ℂ] ℂ) (κ := κ)).symm.toContinuousLinearMap
  map_add' _ _ := by
    ext v
    simp only [ContinuousLinearMap.comp_apply,map_add,add_apply]
  map_smul' _ _ := by
    ext v
    simp only [ContinuousLinearMap.comp_apply,map_smul,smul_apply,RingHom.id_apply]
  cont := (coefficient (F := F) b).continuous.clm_comp continuous_const

theorem finiteModelKernel_apply (α : Form E F ι) (η : Form E (F →L[ℂ] ℂ) κ) :
    finiteModelKernel b α (formModelEquiv η)=wedgeAlgebraic α η b := by
  change coefficient b α ((formModelEquiv (E := E) (F := F →L[ℂ] ℂ) (κ := κ)).symm
    (formModelEquiv η))=_
  rw [formModelEquiv_symm_apply,coefficient_eq_wedge]

theorem finiteModelKernel_injective : Injective (finiteModelKernel (F := F) b) := by
  intro α β h
  apply (wedge_eq_iff b α β).mp
  intro η
  simpa only [finiteModelKernel_apply] using
    congrArg (fun L ↦ L (formModelEquiv η)) h

theorem finiteModelKernel_locallyIntegrable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} {U : Set Y} {α : Y → Form E F ι} (hα : LocallyIntegrableOn α U μ) :
    LocallyIntegrableOn (fun y ↦ finiteModelKernel b (α y)) U μ :=
  ((finiteModelKernel b).restrictScalars ℝ).locallyIntegrableOn_comp hα

end ANNS.ExteriorPairing
