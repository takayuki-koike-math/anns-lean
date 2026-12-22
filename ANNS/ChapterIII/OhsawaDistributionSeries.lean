module

public import ANNS.ChapterIII.OhsawaSupportStages

/-! # ANNS III.2.196. Weak convergence on all test functions by the LF property. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2010000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4800
open Filter Set Function Topology
open ANNS.SmoothFunctions ANNS.TestFunctions
open scoped Distributions ContDiff
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
variable (Ω : Opens Z)

omit [FiniteDimensional ℝ Z] in
theorem test_series_eval (x y : ℕ → StrongDual ℂ (TestFunctions.Space Ω))
    (z : TestFunctions.Space Ω) (m : ℕ) :
    seriesSum x y m z = seriesSum (fun i => x i z) (fun i => y i z) m := by
  let ev : StrongDual ℂ (TestFunctions.Space Ω) →ₗ[ℂ] ℂ :=
    ⟨⟨fun f => f z,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  exact series_map ev x y m

theorem control_distributions :
    CountableControl (fun x y : ℕ → StrongDual ℂ (TestFunctions.Space Ω) =>
      ∃ u : StrongDual ℂ (TestFunctions.Space Ω), ∀ z,
        Tendsto (fun m => seriesSum x y m z) atTop (𝓝 (u z))) := by
  apply (stage_bounds Ω).imp
  intro x y h
  have s (z : TestFunctions.Space Ω) :
      ∃ w, Tendsto (fun m => seriesSum x y m z) atTop (𝓝 w) := by
    obtain ⟨i,a,rfl⟩ := test_on_stage Ω z
    simp only [test_series_eval]
    exact (h i).converges a
  choose f t using s
  let L : TestFunctions.Space Ω →ₗ[ℂ] ℂ := {
    toFun := f
    map_add' a b := by
      refine tendsto_nhds_unique (t _) ?_
      simp only [map_add]
      exact (t a).add (t b)
    map_smul' c a := by
      refine tendsto_nhds_unique (t _) ?_
      simp only [map_smul, RingHom.id_apply]
      exact (t a).const_smul c }
  have hc : Continuous L := by
    apply (continuous_iff_continuous_stage Ω _ (openCompactCover_locally Ω.isOpen)
      (stages_mono Ω) L).mpr
    intro i
    apply (h i).limit_continuous (L.comp (stageInclusion Ω (openCompactCover Ω.isOpen) i).toLinearMap)
    intro z
    have tt := t (stageInclusion Ω (openCompactCover Ω.isOpen) i z)
    simp only [test_series_eval] at tt
    exact tt
  exact ⟨⟨L,hc⟩,t⟩

end ANNS.ChapterIII.Ohsawa.ClosedRange

