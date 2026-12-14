import ANNS.ChapterI.SmoothBundleTestTopology
import ANNS.ChapterI.LocallyLp
import ANNS.ChapterI.RadonCurrents
import ANNS.ChapterI.SmoothBundleFiniteSeminorms
import ANNS.ChapterI.LocallyL1Currents
import ANNS.ChapterI.LocallyLpBundleClasses
import ANNS.ChapterI.FiniteSupportSeminormTopology

/-! A concrete trivial line bundle over the real line, with no assumed cover,
gluing, completeness, or final-topology hypothesis. -/

noncomputable section
open Set Topology Bundle ChartedSpace IsManifold
open scoped ContDiff Manifold ENNReal

namespace SectionSpacesExample

def exhaustion : CompactExhaustion ℝ := CompactExhaustion.choice ℝ

def compactCover : ANNS.SmoothFunctions.CompactCover (univ : Set ℝ) where
  sets := exhaustion
  compact := exhaustion.isCompact
  subset _ := subset_univ _
  covers x _ := exhaustion.exists_mem x

theorem compactCover_locally : compactCover.CoversLocally :=
  fun x _ ↦ exhaustion.exists_mem_nhds x

def cover : ANNS.SmoothBundle.CoordinateCover (E := ℝ) (r := 1) (Trivial ℝ (Fin 1 → ℂ)) where
  Index := Unit
  countable := inferInstance
  chart _ := chartAt ℝ (0 : ℝ)
  chart_smooth _ := chart_mem_maximalAtlas (I := 𝓘(ℝ,ℝ)) (n := ∞) (0 : ℝ)
  trivialization _ := Trivial.trivialization ℝ (Fin 1 → ℂ)
  trivialization_mem _ := ⟨rfl⟩
  source_subset _ := subset_univ _
  covers x := ⟨(),mem_univ x⟩
  compact _ := compactCover
  compact_locally _ := compactCover_locally

-- Compatible coordinate families are equivalent to actual mathlib smooth sections.
example (s : ContMDiffSection 𝓘(ℝ,ℝ) (Fin 1 → ℂ) ∞ (Trivial ℝ (Fin 1 → ℂ))) :
    cover.sectionEquiv (cover.sectionEquiv.symm s) = s :=
  cover.sectionEquiv.apply_symm_apply s

example : CompleteSpace cover.compatible := inferInstance

-- Completeness concerns the constructed LF topology, not the inherited C∞ topology.
example : CompleteSpace (cover.TestSpace exhaustion) := cover.testSpace_complete exhaustion

example : ContinuousSMul ℂ (cover.TestSpace exhaustion) := inferInstance

example (A : Set (cover.TestSpace exhaustion)) (hA : Bornology.IsVonNBounded ℝ A) :
    ∃ n, A ⊆ cover.testStage exhaustion n := cover.testSpace_bounded_subset_stage exhaustion hA

-- Inserting an empty first stage preserves each actual section and the topology.
example (f : cover.TestSpace exhaustion) :
    (cover.changeExhaustion exhaustion exhaustion.shiftr f).val = f.val := rfl

-- A concrete Radon measure acts by the actual integral of the actual section.
example (f : cover.TestSpace exhaustion) :
    cover.measureCurrent (MeasureTheory.Measure.dirac (0 : ℝ)) exhaustion f =
      cover.scalarFunction f.val 0 := by
  rw [cover.measureCurrent_apply]
  exact MeasureTheory.integral_dirac (cover.scalarFunction f.val) 0

def supportPieces : ANNS.FiniteCompactPieces (fun j ↦ (cover.chart j).source)
    (Metric.closedBall (0 : ℝ) 1) :=
  (ANNS.FiniteCompactPieces.exists_of_isCompact (isCompact_closedBall 0 1)
    (fun j ↦ (cover.chart j).open_source)
    (fun _ _ ↦ mem_iUnion.mpr ⟨(),mem_univ _⟩)).some

-- Formula (28) is defined on these actual finite compact pieces and separates fixed-support sections.
example (m : ℕ) (f : cover.supported (Metric.closedBall (0 : ℝ) 1)) :
    cover.supportedFiniteCMseminorm supportPieces (Module.finBasis ℝ ℝ) m f=0 ↔ f=0 :=
  cover.supportedFiniteCMseminorm_eq_zero_iff supportPieces (Module.finBasis ℝ ℝ) m f

-- The local L1 quotient embeds into the actual strong dual of the constructed LF space.
example : Function.Injective (cover.localL1Current MeasureTheory.volume exhaustion) :=
  cover.localL1Current_injective MeasureTheory.volume exhaustion

-- The constant density one recovers the previously constructed measure current.
example (φ : cover.TestSpace exhaustion) :
    cover.densityCurrent MeasureTheory.volume (fun _ ↦ (1 : ℂ))
      continuous_const.locallyIntegrable exhaustion φ =
      cover.measureCurrent MeasureTheory.volume exhaustion φ := by
  simp only [cover.densityCurrent_apply,cover.measureCurrent_apply,one_mul]

end SectionSpacesExample

namespace SectionSpacesExample

-- The exact finite-piece formula generates the inherited fixed-support topology.
example : WithSeminorms
    (cover.supportedFiniteCMseminorm supportPieces (Module.finBasis ℝ ℝ)) :=
  cover.supported_withFiniteCMseminorms supportPieces (Module.finBasis ℝ ℝ) Metric.isClosed_closedBall

example (Q : ANNS.FiniteCompactPieces (fun j ↦ (cover.chart j).source)
    (Metric.closedBall (0 : ℝ) 1)) (m : ℕ) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ f : cover.supported (Metric.closedBall (0 : ℝ) 1),
      cover.supportedFiniteCMseminorm Q (Module.finBasis ℝ ℝ) m f ≤
        c * cover.supportedFiniteCMseminorm supportPieces (Module.finBasis ℝ ℝ) m f :=
  cover.finiteCM_choice_bound supportPieces (Module.finBasis ℝ ℝ) Q Metric.isClosed_closedBall m

-- Actual section classes can be transported to any other genuine coordinate cover.
example (D : ANNS.SmoothBundle.CoordinateCover (E := ℝ) (r := 1) (Trivial ℝ (Fin 1 → ℂ)))
    (s : cover.MeasurableClasses MeasureTheory.volume) :
    (cover.measurableChangeCover MeasureTheory.volume D).symm
      (cover.measurableChangeCover MeasureTheory.volume D s) = s :=
  (cover.measurableChangeCover MeasureTheory.volume D).symm_apply_apply s

example (p : ℝ≥0∞) :
    cover.locallyLpClasses MeasureTheory.volume p ≃ₗ[ℂ]
      cover.compatibleLocallyLpClasses MeasureTheory.volume p :=
  cover.locallyLpGluingEquiv MeasureTheory.volume p

end SectionSpacesExample
