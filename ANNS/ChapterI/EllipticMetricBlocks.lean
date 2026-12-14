module

public import ANNS.ChapterI.EllipticGramFormula
public import ANNS.ChapterI.EllipticHermitianBlocks
public import ANNS.ChapterI.MetricEllipticDecomposition

/-! # Hermitian bundle metrics and positive densities in the partition formula
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (ρ : C.PositiveChartDensity)

def metricEntry (j : C.Index) (a b : Fin r) (y : Chart n) : ℂ :=
  let p := (C.chart j).symm y
  let L := (C.trivialization j).symmₗ ℂ p
  (g.form p).inner (L (Pi.basisFun ℂ (Fin r) a)) (L (Pi.basisFun ℂ (Fin r) b))

/-- Coordinate definition of smoothness of the Hermitian metric. -/
def SmoothHermitian : Prop :=
  ∀ j a b,ContDiffOn ℝ ∞ (C.metricEntry g j a b) (C.chart j).target

def SmoothDensity : Prop :=
  ∀ j,ContDiffOn ℝ ∞ (ρ.density j) (C.chart j).target

def metricBlock (j : C.Index) (y : Chart n) : Block r :=
  let p := (C.chart j).symm y
  hermitianBlock (g.form p) ((C.trivialization j).symmₗ ℂ p) (ρ.density j y)

theorem metricBlock_smooth (hg : C.SmoothHermitian g) (hρ : C.SmoothDensity ρ)
    (j : C.Index) (a b : Fin r) :
    ContDiffOn ℝ ∞ (fun y ↦ C.metricBlock g ρ j y a b) (C.chart j).target :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn (hρ j)).mul (hg j a b)

theorem metricBlock_positive (j : C.Index) {y : Chart n} (hy : y ∈ (C.chart j).target) :
    PositiveBlock (C.metricBlock g ρ j y) := by
  apply hermitianBlock_positive _ _ _ (ρ.positive j y hy)
  intro u v he
  have h := congrArg ((C.trivialization j).linearMapAt ℂ ((C.chart j).symm y)) he
  simpa only [(C.trivialization j).linearMapAt_symmₗ
    (C.source_subset j ((C.chart j).map_target hy))] using h

theorem metricBlock_integrand (i : P.Index) (s f : C.compatible) (y : Chart n) :
    C.localEnergy P (C.metricBlock g ρ (P.chart i)) i s f y =
    C.sobolevMetricInnerIntegrand P g ρ s f i y :=
  hermitianBlock_pair _ _ _ _ _

theorem metricBlock_integral (s f : C.compatible) :
    C.sobolevMetricInner P g ρ s f =
    ∑ i : P.Index, ∫ y,C.localEnergy P (C.metricBlock g ρ (P.chart i)) i s f y := by
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [← C.metricBlock_integrand P g ρ i s f]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hz : C.localVector P f i y = 0 := C.sobolevVector_zero_outside_carrier P f i hy
  rw [localEnergy,hz,gramPair_zero]

theorem metric_pairing_smooth (s f : C.compatible) :
    inner ℂ ((C.metricSobolevEquiv P g ρ).symm (C.sobolevInclusion P 0 s))
      ((C.metricSobolevEquiv P g ρ).symm (C.sobolevInclusion P 0 f)) =
      C.sobolevMetricInner P g ρ s f := by
  rw [← C.metricSobolevEquiv_inclusion P g ρ s,← C.metricSobolevEquiv_inclusion P g ρ f,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,
    metricInclusion_inner]

theorem metric_gram_formula (hg : C.SmoothHermitian g) (hρ : C.SmoothDensity ρ) :
    C.GramFormula P (C.metricSobolevEquiv P g ρ).symm (fun i ↦ C.metricBlock g ρ (P.chart i)) :=
  ⟨fun i ↦ C.metricBlock_smooth g ρ hg hρ (P.chart i),
    fun i _ ↦ C.metricBlock_positive g ρ (P.chart i),
    fun s f ↦ (C.metric_pairing_smooth P g ρ s f).trans (C.metricBlock_integral P g ρ s f)⟩

end ANNS.SmoothBundle.CoordinateCover
