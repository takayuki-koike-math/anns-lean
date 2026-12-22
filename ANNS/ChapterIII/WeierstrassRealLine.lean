module

public import ANNS.ChapterIII.WeierstrassStrata

/-! # Root and cut strata on an open subset of the one-coordinate real space -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open ANNS.SimplicialStars Set Filter Topology
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {I : Type} [Finite I] {n d : ℕ} {U : Set (Fin 1 → ℝ)}

theorem real_line_base (hu : IsOpen U) (D : I → (Fin 1 → ℝ) → ℂ)
    (hd : ∀ i, AnalyticOnNhd ℝ (D i) U) :
    ∃ ι : Type, ∃ T : Triangulation U ι, ∀ i, OnFaces T {y | D i y.val = 0} := by
  let _ : LocallyCompactSpace U := hu.locallyCompactSpace
  refine real_chart_base (E := ℂ) (normed_open hu) (fun i => {x | D i x.val = 0}) ?_
  intro i x
  let _ : Nonempty U := ⟨x⟩
  let e : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  have he : IsOpenEmbedding (fun y : U => e y.val) :=
    e.toHomeomorph.isOpenEmbedding.comp hu.isOpenEmbedding_subtypeVal
  refine ⟨he.toOpenPartialHomeomorph (fun y : U => e y.val),D i ∘ e.symm,trivial,?_,?_⟩
  · exact (hd i x.val x.property).comp_of_eq (e.symm.analyticAt (e x.val)) (e.symm_apply_apply _)
  exact Eventually.of_forall fun y => by
    change D i y.val = 0 ↔ D i (e.symm (e y.val)) = 0
    rw [e.symm_apply_apply]

theorem real_line_strata {a : (Fin 1 → ℝ) → Fin n → ℂ} {b : I → Fin d → (Fin 1 → ℝ) → ℂ}
    (hu : IsOpen U) (ha : ∀ i, AnalyticOnNhd ℝ (fun t => a t i) U)
    (hb : ∀ i j, AnalyticOnNhd ℝ (b i j) U) :
    ∃ ι : Type, ∃ T : Triangulation U ι,
      OnFaces T {y | ((proj (family U a)) ⁻¹' {y}).ncard < n} ∧
      Stratifies (family U a) (marks U b) T := by
  obtain ⟨ι,T,h⟩ := real_line_base hu _ (analytic_tests ha hb)
  exact ⟨ι,T,reduce_tests h⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
