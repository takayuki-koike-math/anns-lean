module

public import ANNS.ChapterI.LocalL2Separation
public import ANNS.ChapterI.SobolevHilbertJets

/-! # Smooth sections inside the actual locally L² quotient

The quotient class comes from the actual glued section. Its localized L²
coordinates are exactly the order-zero coordinates used in the Sobolev
completion. This does not assert completeness or smooth density of the
whole locally L² quotient.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (P : SquareSmoothPartition (E := E) (fun j ↦ (C.chart j).source))

theorem glue_locallyL2 (f : C.compatible) : C.LocallyLpSection μ 2 (C.glue f) := by
  intro j a
  have hc : ContinuousOn (fun y ↦ C.sectionCoordinate (C.glue f) j y a) (C.chart j).target :=
    (f.val j a).property.1.continuousOn.congr (fun y hy ↦ congrFun (C.coordinate_glue f j hy) a)
  apply (LocalLp.on_iff_compact (C.chart j).open_target).mpr
  intro K hKU hK
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨c,hcK⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
  apply MemLp.of_bound ((hc.mono hKU).aestronglyMeasurable_of_isCompact hK hK.measurableSet) c
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  exact hcK y hy

def smoothLocalL2Rep : C.compatible →ₗ[ℂ] C.localL2Representatives μ where
  toFun f := ⟨⟨C.glue f,C.locallyLpSection_measurable μ 2 (C.glue_locallyL2 μ f)⟩,
    (C.measurableClassMk_mem_locallyLp_iff μ 2 _).mpr (C.glue_locallyL2 μ f)⟩
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact (C.globalEvaluation x).map_add f g
  map_smul' c f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact (C.globalEvaluation x).map_smul c f

def smoothLocalL2Class : C.compatible →ₗ[ℂ] C.locallyLpClasses μ 2 :=
  (C.localL2ClassMap μ).comp (C.smoothLocalL2Rep μ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem localizedL2Function_glue (f : C.compatible) (i : P.Index) (a : Fin r) :
    C.localizedL2Function P (C.glue f) i a=C.sobolevCoordinate P f i a := by
  funext y
  by_cases hy : y ∈ (C.chart (P.chart i)).target
  · simp only [localizedL2Function,sobolevCoordinate,indicator_of_mem hy,localizedL2Raw,
      sobolevRaw,sectionCoordinate,C.coordinate_glue f (P.chart i) hy]
  · simp only [localizedL2Function,sobolevCoordinate,indicator_of_notMem hy]

theorem localL2Jet_smooth (f : C.compatible) (i : P.Index) (a : Fin r)
    {d : ℕ} (b : Fin d → E) :
    C.localL2JetLM μ P (C.smoothLocalL2Class μ f) (i,a)=
      SmoothFields.partialL2 b μ (SmoothFields.zeroIndex d) (C.sobolevCoordinateLM P i a f) := by
  rw [show C.smoothLocalL2Class μ f=C.localL2ClassMap μ (C.smoothLocalL2Rep μ f) from rfl,
    C.localL2JetLM_classMap μ P]
  apply Lp.ext
  filter_upwards [C.localizedL2RepLM_ae μ P (C.smoothLocalL2Rep μ f) i a,
    SmoothFields.partialL2_ae b μ (SmoothFields.zeroIndex d) (C.sobolevCoordinateLM P i a f)] with y hy hz
  change C.localizedL2RepLM μ P i a (C.smoothLocalL2Rep μ f) y=
    SmoothFields.partialL2 b μ (SmoothFields.zeroIndex d) (C.sobolevCoordinateLM P i a f) y
  rw [hy,hz]
  change C.localizedL2Function P (C.glue f) i a y=
    SmoothFields.partialLM b (SmoothFields.zeroIndex d) (C.sobolevCoordinateLM P i a f) y
  rw [SmoothFields.partial_zero,C.localizedL2Function_glue P]
  rfl

include P in
theorem smoothLocalL2Class_injective : Injective (C.smoothLocalL2Class μ) := by
  intro f g h
  apply C.sobolevCoordinate_injective P
  funext i a
  apply SmoothFields.partialL2_zero_injective (fun _ : Fin 0 ↦ (0 : E)) μ
  rw [← C.localL2Jet_smooth μ P f i a,← C.localL2Jet_smooth μ P g i a,h]

end ANNS.SmoothBundle.CoordinateCover
