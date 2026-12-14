module

public import ANNS.ChapterI.LocallyLpBundleClasses
public import ANNS.ChapterI.SobolevCoordinateJets

/-! # Actual localized L² coordinates of locally L² bundle sections

This construction starts with the existing measurable-section quotient.
Local L² on chart domains and compact support of the square weights prove
global L² membership of their zero extensions. No smoothness of the section
and no identification with a completion are assumed.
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
    (μ : Measure E)
    (P : SquareSmoothPartition (E := E) (fun j ↦ (C.chart j).source))

def localL2Representatives : Submodule ℂ (C.measurableSections μ) :=
  (C.locallyLpClasses μ 2).comap (C.measurableClassMk μ)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem localL2Representative_spec (s : C.localL2Representatives μ) :
    C.LocallyLpSection μ 2 s.val.val :=
  (C.measurableClassMk_mem_locallyLp_iff μ 2 s.val).mp s.property

def localL2ClassMap : C.localL2Representatives μ →ₗ[ℂ] C.locallyLpClasses μ 2 where
  toFun s := ⟨C.measurableClassMk μ s.val,s.property⟩
  map_add' s t := Subtype.ext ((C.measurableClassMk μ).map_add s.val t.val)
  map_smul' a s := Subtype.ext ((C.measurableClassMk μ).map_smul a s.val)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem localL2ClassMap_surjective : Surjective (C.localL2ClassMap μ) := by
  rintro ⟨s,hs⟩
  induction s using Submodule.Quotient.induction_on with
  | H s => exact ⟨⟨s,hs⟩,rfl⟩

def localizedL2Raw (s : ∀ x,B x) (i : P.Index) (a : Fin r) (y : E) : ℂ :=
  (P.weight i ((C.chart (P.chart i)).symm y) : ℂ) * C.sectionCoordinate s (P.chart i) y a

def localizedL2Function (s : ∀ x,B x) (i : P.Index) (a : Fin r) : E → ℂ :=
  (C.chart (P.chart i)).target.indicator (C.localizedL2Raw P s i a)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem localizedL2Raw_zero (s : ∀ x,B x) (i : P.Index) (a : Fin r) :
    ∀ y ∈ (C.chart (P.chart i)).target,y ∉ C.sobolevCarrier P i →
      C.localizedL2Raw P s i a y=0 := by
  intro y hy hn
  have hz : (C.chart (P.chart i)).symm y ∉ tsupport (P.weight i) :=
    fun h ↦ hn ⟨_,h,(C.chart (P.chart i)).right_inv hy⟩
  simp only [localizedL2Raw,image_eq_zero_of_notMem_tsupport hz,Complex.ofReal_zero,zero_mul]

theorem localizedL2_memLp (s : ∀ x,B x) (hs : C.LocallyLpSection μ 2 s)
    (i : P.Index) (a : Fin r) : MemLp (C.localizedL2Function P s i a) 2 μ := by
  have hw : ContinuousOn (fun y ↦ (P.weight i ((C.chart (P.chart i)).symm y) : ℂ))
      (C.chart (P.chart i)).target :=
    Complex.continuous_ofReal.comp_continuousOn ((P.weight i).property.continuous.comp_continuousOn
      (C.chart (P.chart i)).continuousOn_symm)
  have hl := (hs (P.chart i) a).mul_continuousOn (C.chart (P.chart i)).open_target hw
  have hk : MemLp (C.localizedL2Raw P s i a) 2 (μ.restrict (C.sobolevCarrier P i)) :=
    hl.memLp_compact (C.sobolevCarrier_subset P i) (C.sobolevCarrier_compact P i)
  have he : C.localizedL2Function P s i a=
      (C.sobolevCarrier P i).indicator (C.localizedL2Raw P s i a) := by
    funext y
    by_cases hy : y ∈ C.sobolevCarrier P i
    · simp only [localizedL2Function,indicator_of_mem hy,
        indicator_of_mem (C.sobolevCarrier_subset P i hy)]
    · rw [indicator_of_notMem hy,localizedL2Function]
      by_cases ht : y ∈ (C.chart (P.chart i)).target
      · rw [indicator_of_mem ht,C.localizedL2Raw_zero P s i a y ht hy]
      · exact indicator_of_notMem ht _
  rw [he]
  exact (memLp_indicator_iff_restrict (C.sobolevCarrier_compact P i).measurableSet.nullMeasurableSet).mpr hk

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem localizedL2Function_add (s t : ∀ x,B x) (i : P.Index) (a : Fin r) :
    C.localizedL2Function P (s+t) i a=C.localizedL2Function P s i a+C.localizedL2Function P t i a := by
  funext y
  by_cases hy : y ∈ (C.chart (P.chart i)).target
  · simp only [localizedL2Function,indicator_of_mem hy,localizedL2Raw,sectionCoordinate,
      Pi.add_apply,map_add,mul_add]
  · simp only [localizedL2Function,indicator_of_notMem hy,Pi.add_apply,add_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem localizedL2Function_smul (c : ℂ) (s : ∀ x,B x) (i : P.Index) (a : Fin r) :
    C.localizedL2Function P (c • s) i a=c • C.localizedL2Function P s i a := by
  funext y
  by_cases hy : y ∈ (C.chart (P.chart i)).target
  · simp only [localizedL2Function,indicator_of_mem hy,localizedL2Raw,sectionCoordinate,
      Pi.smul_apply,map_smul,smul_eq_mul]
    ring
  · simp only [localizedL2Function,indicator_of_notMem hy,Pi.smul_apply,smul_zero]

def localizedL2RepLM (i : P.Index) (a : Fin r) : C.localL2Representatives μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun s := (C.localizedL2_memLp μ P s.val.val (C.localL2Representative_spec μ s) i a).toLp
    (C.localizedL2Function P s.val.val i a)
  map_add' s t := by
    simp only [Submodule.coe_add,C.localizedL2Function_add P]
    exact MemLp.toLp_add
      (C.localizedL2_memLp μ P s.val.val (C.localL2Representative_spec μ s) i a)
      (C.localizedL2_memLp μ P t.val.val (C.localL2Representative_spec μ t) i a)
  map_smul' c s := by
    simp only [Submodule.coe_smul,C.localizedL2Function_smul P,RingHom.id_apply]
    exact MemLp.toLp_const_smul c
      (C.localizedL2_memLp μ P s.val.val (C.localL2Representative_spec μ s) i a)

theorem localizedL2RepLM_ae (s : C.localL2Representatives μ) (i : P.Index) (a : Fin r) :
    C.localizedL2RepLM μ P i a s =ᵐ[μ] C.localizedL2Function P s.val.val i a :=
  MemLp.coeFn_toLp (C.localizedL2_memLp μ P s.val.val (C.localL2Representative_spec μ s) i a)

omit [FiniteDimensional ℝ E] in
theorem localizedL2Function_congr_ae {s t : ∀ x,B x} (h : C.AESectionEq μ s t)
    (i : P.Index) (a : Fin r) :
    C.localizedL2Function P s i a =ᵐ[μ] C.localizedL2Function P t i a := by
  filter_upwards [(ae_restrict_iff' (C.chart (P.chart i)).open_target.measurableSet).mp (h (P.chart i))]
    with y hy
  by_cases ht : y ∈ (C.chart (P.chart i)).target
  · simp only [localizedL2Function,indicator_of_mem ht,localizedL2Raw,sectionCoordinate,hy ht]
  · simp only [localizedL2Function,indicator_of_notMem ht]

end ANNS.SmoothBundle.CoordinateCover
