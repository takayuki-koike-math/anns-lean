module

public import ANNS.ChapterI.LocalL1FormClasses
public import ANNS.ChapterI.ExteriorPairingSeparation
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Local L1 forms embed into currents in every degree, ANNS I.8.19

The proof uses the actual exterior pairing, its proved separation property,
and mathlib's vector-valued fundamental lemma for smooth compactly supported
tests. Completeness of the coefficient space suffices; no finite-dimensional
coefficient assumption or additional mathematical input is used.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [FiniteDimensional ℝ E] [CompleteSpace F]
    [MeasurableSpace E] [BorelSpace E]
    (b : Module.Basis (ι ⊕ κ) ℝ E) (μ : Measure E) (Ω : TopologicalSpace.Opens E)

theorem formCurrent_ae_zero_of_eq_zero (α : E → Form E F ι)
    (hα : LocallyIntegrableOn α Ω μ) (hT : formCurrent b μ Ω α hα=0) :
    α =ᵐ[μ.restrict Ω] 0 := by
  change ∀ᵐ x ∂μ.restrict Ω,α x=0
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  apply Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hα
  intro g hg hgs hgΩ
  let ψ : TestFunction Ω ℝ ⊤ := ⟨g,hg,hgs,hgΩ⟩
  have hi : Integrable (fun x ↦ g x • α x) μ := ψ.integrable_smul hα
  apply eq_zero_of_wedge_eq_zero b
  intro β
  let η : TestForms (F := F) (κ := κ) Ω :=
    ⟨fun x ↦ g x • β,hg.smul contDiff_const,hgs.smul_right,
      (tsupport_smul_subset_left g (fun _ ↦ β)).trans hgΩ⟩
  have hh := congrArg (fun T : StrongDual ℂ (TestForms (F := F) (κ := κ) Ω) ↦ T η) hT
  rw [formCurrent_apply] at hh
  change (∫ x,wedgeAlgebraic (α x) (g x • β) b ∂μ)=0 at hh
  rw [← coefficient_eq_wedge]
  have hcomm := (((coefficient (F := F) b).flip β).restrictScalars ℝ).integral_comp_comm hi
  change (((coefficient (F := F) b).flip β).restrictScalars ℝ)
    (∫ x,g x • α x ∂μ)=0
  rw [← hcomm]
  convert hh using 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun x ↦ by
    change coefficient b (g x • α x) β=wedgeAlgebraic (α x) (g x • β) b
    rw [← coefficient_eq_wedge]
    rw [(coefficient b).map_smul_of_tower (g x) (α x)]
    change g x • coefficient b (α x) β=coefficient b (α x) (g x • β)
    exact ((coefficient b (α x)).map_smul_of_tower (g x) β).symm)

theorem formCurrent_eq_zero_iff (α : E → Form E F ι)
    (hα : LocallyIntegrableOn α Ω μ) :
    formCurrent b μ Ω α hα=0 ↔ α =ᵐ[μ.restrict Ω] 0 := by
  constructor
  · exact formCurrent_ae_zero_of_eq_zero b μ Ω α hα
  · intro h
    have hz : LocallyIntegrableOn (fun _ : E ↦ (0 : Form E F ι)) Ω μ :=
      (integrable_zero E (Form E F ι) μ).locallyIntegrable.locallyIntegrableOn _
    rw [formCurrent_ae_restrict_congr b μ Ω hα hz h]
    ext η
    simp only [formCurrent_apply,← coefficient_eq_wedge,map_zero,zero_apply,
      integral_zero]

/-- The actual local L1 a.e. quotient embeds into the actual test-form strong dual. -/
theorem localL1FormCurrent_injective : Injective (localL1FormCurrent (F := F) μ Ω b) := by
  apply (localL1FormCurrent (F := F) μ Ω b).ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro α hα
  apply Subtype.ext
  apply AEEqFun.ext
  have h := formCurrent_ae_zero_of_eq_zero b μ Ω α.val α.property hα
  exact h.trans AEEqFun.coeFn_zero.symm

end ANNS.ExteriorPairing
