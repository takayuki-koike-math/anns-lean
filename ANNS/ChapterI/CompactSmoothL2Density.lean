module

public import ANNS.ChapterI.CompactSmoothL2Jets
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! # Density of the actual compactly supported smooth scalar functions in L²

This specializes mathlib's smooth approximation theorem and connects its
representatives with the project's existing compact smooth function space.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory Topology
open scoped ContDiff

namespace ANNS.SmoothFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

def compactL2 : compactSubmodule E →ₗ[ℂ] Lp ℂ 2 μ :=
  partialL2 (fun _ : Fin 0 ↦ (0 : E)) μ (zeroIndex 0)

omit [FiniteDimensional ℝ E] in
theorem compactL2_ae (f : compactSubmodule E) :
    (compactL2 μ f : E → ℂ) =ᵐ[μ] f.val.val := by
  have h := partialL2_ae (fun _ : Fin 0 ↦ (0 : E)) μ (zeroIndex 0) f
  change (compactL2 μ f : E → ℂ) =ᵐ[μ]
    partialLM (fun _ : Fin 0 ↦ (0 : E)) (zeroIndex 0) f at h
  rwa [partial_zero] at h

theorem compactL2_dense : DenseRange (compactL2 (E := E) μ) := by
  apply (Lp.dense_hasCompactSupport_contDiff (E := E) (F := ℂ) (μ := μ)
    (p := 2) (by norm_num)).mono
  rintro v ⟨f,hvf,hfc,hfs⟩
  refine ⟨⟨ofContDiff E ℂ f hfs,hfc⟩,?_⟩
  apply Lp.ext
  exact (compactL2_ae μ _).trans hvf.symm

end ANNS.SmoothFields
