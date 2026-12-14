module

public import ANNS.ChapterI.LocalFormCurrents
public import Mathlib.MeasureTheory.Function.AEEqFun

/-! # The actual local L1 quotient of arbitrary-degree vector-valued forms

The current map factors through a.e. equality on the coordinate domain.
This file asserts linearity and representative independence; the general
nondegeneracy/injectivity and global bundle gluing remain separate tasks.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Set Function Filter Topology MeasureTheory

namespace ANNS.ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (Ω : TopologicalSpace.Opens E)

def localL1Forms : Submodule ℂ (E →ₘ[μ.restrict Ω] Form E F ι) where
  carrier := {α | LocallyIntegrableOn α Ω μ}
  zero_mem' := by
    have hz : LocallyIntegrableOn (fun _ : E ↦ (0 : Form E F ι)) Ω μ :=
      (integrable_zero E (Form E F ι) μ).locallyIntegrable.locallyIntegrableOn _
    exact LocallyIntegrableOn.congr AEEqFun.coeFn_zero.symm hz
  add_mem' := fun hα hβ ↦ LocallyIntegrableOn.congr (AEEqFun.coeFn_add _ _).symm (hα.add hβ)
  smul_mem' := fun c _ hα ↦ LocallyIntegrableOn.congr (AEEqFun.coeFn_smul _ _).symm (hα.smul c)

omit [DecidableEq ι] [BorelSpace E] in
theorem mk_mem_localL1Forms (α : E → Form E F ι)
    (hα : AEStronglyMeasurable α (μ.restrict Ω)) :
    AEEqFun.mk α hα ∈ localL1Forms μ Ω ↔ LocallyIntegrableOn α Ω μ :=
  ⟨LocallyIntegrableOn.congr (AEEqFun.coeFn_mk α hα),
    LocallyIntegrableOn.congr (AEEqFun.coeFn_mk α hα).symm⟩

variable (b : Module.Basis (ι ⊕ κ) ℝ E)

/-- The local form-current map is defined on a.e. classes, rather than pointwise representatives. -/
def localL1FormCurrent : localL1Forms (F := F) (ι := ι) μ Ω →ₗ[ℂ]
    StrongDual ℂ (TestForms (F := F) (κ := κ) Ω) where
  toFun α := formCurrent b μ Ω α.val α.property
  map_add' α β := by
    exact (formCurrent_ae_restrict_congr b μ Ω (α+β).property (α.property.add β.property)
      (AEEqFun.coeFn_add α.val β.val)).trans (formCurrent_add b μ Ω α.property β.property)
  map_smul' c α := by
    exact (formCurrent_ae_restrict_congr b μ Ω (c • α).property (α.property.smul c)
      (AEEqFun.coeFn_smul c α.val)).trans (formCurrent_smul b μ Ω c α.property)

theorem localL1FormCurrent_apply (α : localL1Forms (F := F) (ι := ι) μ Ω)
    (η : TestForms (F := F) (κ := κ) Ω) :
    localL1FormCurrent μ Ω b α η = ∫ x,wedgeAlgebraic (α.val x) (η x) b ∂μ :=
  formCurrent_apply b μ Ω α.val α.property η

theorem localL1FormCurrent_mk (α : E → Form E F ι)
    (hα : AEStronglyMeasurable α (μ.restrict Ω)) (hL : LocallyIntegrableOn α Ω μ) :
    localL1FormCurrent μ Ω b ⟨AEEqFun.mk α hα,(mk_mem_localL1Forms μ Ω α hα).mpr hL⟩ =
      formCurrent b μ Ω α hL :=
  formCurrent_ae_restrict_congr b μ Ω
    (LocallyIntegrableOn.congr (AEEqFun.coeFn_mk α hα).symm hL) hL (AEEqFun.coeFn_mk α hα)

end ANNS.ExteriorPairing
