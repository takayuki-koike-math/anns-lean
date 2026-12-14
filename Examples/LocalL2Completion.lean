module

import ANNS.ChapterI.SobolevLocalL2Jets

/-! Downstream use on actual measurable classes, without assuming their
completeness, smooth density, or equality with a Sobolev completion. -/

noncomputable section
open Function Bundle MeasureTheory Set
open scoped ContDiff Manifold
open ANNS

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : SmoothBundle.CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

example : CompleteSpace (C.LocalL2Space volume P) := inferInstance

example (s : C.LocalL2Space volume P) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : C.compatible,dist (C.smoothLocalL2Inclusion P volume f) s < ε := by
  obtain ⟨y,⟨f,rfl⟩,hf⟩ := Metric.mem_closure_iff.mp (C.smoothLocalL2Inclusion_dense P volume s) ε hε
  exact ⟨f,by simpa only [dist_comm] using hf⟩

example (s : C.LocalL2Space volume P) :
    ∃ f : C.SobolevSpace P 0,C.sobolevLocalL2Equiv P f=s ∧ ‖f‖=‖s‖ :=
  ⟨(C.sobolevLocalL2Equiv P).symm s,(C.sobolevLocalL2Equiv P).apply_symm_apply s,
    (C.sobolevLocalL2Equiv P).symm.norm_map s⟩

example (k : ℕ) (f g : C.SobolevSpace P k)
    (h : C.sobolevToLocalL2 P k f=C.sobolevToLocalL2 P k g) : f=g :=
  C.sobolevToLocalL2_injective P k h

example (k : ℕ) (f : C.SobolevSpace P k) :
    (∑ z : P.Index × Fin r,
      ‖C.localL2Coordinate P z.1 z.2 (C.sobolevToLocalL2 P k f)‖^2) ≤ ‖f‖^2 := by
  rw [← C.localL2_norm_sq_coordinates P]
  exact pow_le_pow_left₀ (norm_nonneg _) (C.sobolevToLocalL2_norm_le P k f) 2
