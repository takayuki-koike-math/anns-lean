module

public import ANNS.ChapterI.SobolevWeakJets
public import ANNS.ChapterI.SmoothBundleTopology
public import ANNS.ChapterI.BundleChartCompactValues

/-! # Frechet continuity of the actual compact L² localization

The native smooth-section topology continuously controls the uniform norm
on every compact localization carrier. Its actual integral L² bound then
proves continuity into the localized L² space. No Sobolev embedding or
compactness theorem is used as an input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothPartials ANNS.SmoothFields

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

instance sobolevCarrier_compactSpace (i : P.Index) : CompactSpace (C.sobolevCarrier P i) :=
  isCompact_iff_compactSpace.mp (C.sobolevCarrier_compact P i)

def sobolevCompactRestrictionLM (i : P.Index) (a : Fin r) :
    C.compatible →ₗ[ℂ] C(C.sobolevCarrier P i,ℂ) where
  toFun f := ⟨fun x ↦ C.sobolevCoordinate P f i a x.val,
    (C.sobolevCoordinate_smooth P f i a).continuous.comp continuous_subtypeVal⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro x
    exact congrArg (fun h : compactSubmodule (Fin n → ℝ) ↦ h.val.val x.val)
      ((C.sobolevCoordinateLM P i a).map_add f g)
  map_smul' c f := by
    apply ContinuousMap.ext
    intro x
    exact congrArg (fun h : compactSubmodule (Fin n → ℝ) ↦ h.val.val x.val)
      ((C.sobolevCoordinateLM P i a).map_smul c f)

theorem sobolevCompactRestriction_continuous (i : P.Index) (a : Fin r) :
    Continuous (C.sobolevCompactRestrictionLM P i a) := by
  have hp (x : C.sobolevCarrier P i) : Continuous (fun f : C.compatible ↦ C.sobolevCoordinate P f i a x.val) := by
    have hx := C.sobolevCarrier_subset P i x.property
    have hc : Continuous (fun f : C.compatible ↦
        (P.weight i ((C.chart (P.chart i)).symm x.val) : ℂ)*C.coordinateEvaluation (P.chart i) x.val f a) := continuous_const.mul
      (((ContinuousLinearMap.proj a).comp (C.coordinateEvaluation (P.chart i) x.val)).continuous)
    apply hc.congr
    intro f
    rw [C.coordinateEvaluation_apply f (P.chart i) hx]
    simp only [sobolevCoordinate,indicator_of_mem hx,sobolevRaw,coordinateValue]
  apply FrechetClosedGraph.continuous_of_graph_closed ((C.sobolevCompactRestrictionLM P i a).restrictScalars ℝ)
  have hc : IsClosed {z : C.compatible × C(C.sobolevCarrier P i,ℂ) |
      ∀ x,z.2 x=C.sobolevCoordinate P z.1 i a x.val} := by
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_eq
      ((ContinuousMap.evalCLM ℂ x).continuous.comp continuous_snd) ((hp x).comp continuous_fst)
  convert hc using 1
  ext z
  exact ContinuousMap.ext_iff

def sobolevCompactRestriction (i : P.Index) (a : Fin r) :
    C.compatible →L[ℂ] C(C.sobolevCarrier P i,ℂ) :=
  ⟨C.sobolevCompactRestrictionLM P i a,C.sobolevCompactRestriction_continuous P i a⟩

def sobolevZeroCoordinateLM (i : P.Index) (a : Fin r) :
    C.compatible →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Fin n → ℝ)) :=
  (partialL2 (Pi.basisFun ℝ (Fin n)) volume (zeroIndex n)).comp (C.sobolevCoordinateLM P i a)

theorem sobolevZeroCoordinate_norm_sq (i : P.Index) (a : Fin r) (f : C.compatible) :
    ‖C.sobolevZeroCoordinateLM P i a f‖^2=∫ x : Fin n → ℝ,‖C.sobolevCoordinate P f i a x‖^2 := by
  change ‖partialL2 (Pi.basisFun ℝ (Fin n)) volume (zeroIndex n) (C.sobolevCoordinateLM P i a f)‖^2=_
  rw [partialL2_norm_sq]
  have he := partial_zero (Pi.basisFun ℝ (Fin n)) (C.sobolevCoordinateLM P i a f)
  change partialLM _ _ _=_ at he
  change (∫ x : Fin n → ℝ,‖partialLM _ _ _ x‖^2)=_
  rw [he]
  rfl

theorem sobolevZeroCoordinate_bound (i : P.Index) (a : Fin r) (f : C.compatible) :
    ‖C.sobolevZeroCoordinateLM P i a f‖ ≤
      Real.sqrt (volume.real (C.sobolevCarrier P i))*‖C.sobolevCompactRestriction P i a f‖ := by
  let K := C.sobolevCarrier P i
  have hK := C.sobolevCarrier_compact P i
  have hz (x : Fin n → ℝ) (hx : x ∉ K) : C.sobolevCoordinate P f i a x=0 := by
    by_cases hy : x ∈ (C.chart (P.chart i)).target
    · rw [sobolevCoordinate,indicator_of_mem hy]
      exact C.sobolevRaw_zero P f i a x hy hx
    · rw [sobolevCoordinate,indicator_of_notMem hy]
  have he : (∫ x : Fin n → ℝ,‖C.sobolevCoordinate P f i a x‖^2)=
      ∫ x in K,‖C.sobolevCoordinate P f i a x‖^2 := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [hz x hx]
  have hi : IntegrableOn (fun x ↦ ‖C.sobolevCoordinate P f i a x‖^2) K :=
    (((C.sobolevCoordinate_smooth P f i a).continuous.norm).pow 2).continuousOn.integrableOn_compact hK
  have hb : (∫ x in K,‖C.sobolevCoordinate P f i a x‖^2) ≤
      volume.real K*‖C.sobolevCompactRestriction P i a f‖^2 := by
    calc
      _ ≤ ∫ _x in K,‖C.sobolevCompactRestriction P i a f‖^2 := by
        apply setIntegral_mono_on hi (integrableOn_const hK.measure_lt_top.ne) hK.measurableSet
        intro x hx
        exact pow_le_pow_left₀ (norm_nonneg _) ((C.sobolevCompactRestriction P i a f).norm_coe_le_norm ⟨x,hx⟩) 2
      _ = _ := by rw [setIntegral_const]; simp [smul_eq_mul]
  have hn := C.sobolevZeroCoordinate_norm_sq P i a f
  rw [he] at hn
  have hs := Real.sq_sqrt (measureReal_nonneg : 0 ≤ volume.real K)
  have hsq : (Real.sqrt (volume.real K)*‖C.sobolevCompactRestriction P i a f‖)^2=
      volume.real K*‖C.sobolevCompactRestriction P i a f‖^2 := by rw [mul_pow,hs]
  change ‖C.sobolevZeroCoordinateLM P i a f‖ ≤ Real.sqrt (volume.real K)*‖C.sobolevCompactRestriction P i a f‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [hn,hsq]
  exact hb

theorem sobolevZeroCoordinate_continuous (i : P.Index) (a : Fin r) :
    Continuous (C.sobolevZeroCoordinateLM P i a) := by
  apply continuous_of_continuousAt_zero (C.sobolevZeroCoordinateLM P i a)
  change Tendsto (C.sobolevZeroCoordinateLM P i a) (𝓝 0)
    (𝓝 (C.sobolevZeroCoordinateLM P i a 0))
  rw [map_zero]
  apply squeeze_zero_norm (C.sobolevZeroCoordinate_bound P i a)
  have hc : Continuous (fun f : C.compatible ↦
      Real.sqrt (volume.real (C.sobolevCarrier P i))*‖C.sobolevCompactRestriction P i a f‖) :=
    continuous_const.mul (C.sobolevCompactRestriction P i a).continuous.norm
  simpa only [map_zero,norm_zero,mul_zero] using hc.tendsto (0 : C.compatible)

def sobolevZeroCoordinate (i : P.Index) (a : Fin r) :
    C.compatible →L[ℂ] Lp ℂ 2 (volume : Measure (Fin n → ℝ)) :=
  ⟨C.sobolevZeroCoordinateLM P i a,C.sobolevZeroCoordinate_continuous P i a⟩

end ANNS.SmoothBundle.CoordinateCover
