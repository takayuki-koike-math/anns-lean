import ANNS.ChapterI.VariablePhaseLaplacian
import ANNS.ChapterI.VariableLaplacianEstimate

/-! A genuine variable principal coefficient exp(i*x), with a rank-three
Hilbert fiber. Its maximal weak domain is H2, with an explicit H2 estimate.
-/

noncomputable section
open MeasureTheory TemperedDistribution ANNS.VariableScalarLaplacian
open scoped SchwartzMap

example (u : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) :
    u ∈ (maximal (F := EuclideanSpace ℂ (Fin 3)) (phase (ContinuousLinearMap.id ℝ ℝ)) 0).domain ↔
      MemSobolev 2 2 (Lp.toTemperedDistributionCLM _ volume 2 u) :=
  phase_maximal_domain _ u

example {a b c : ℝ → ℂ} (hat : a.HasTemperateGrowth) (hbt : b.HasTemperateGrowth)
    (hct : c.HasTemperateGrowth) (hab : ∀ x,a x*b x=1)
    (hb : MemLp b ⊤ volume) (hc : MemLp c ⊤ volume)
    {u v : Lp ℂ 2 (volume : Measure ℝ)} (hP : (u,v) ∈ (maximal a c).graph) :
    ∃ w : BesselPotentialSpace ℝ ℂ 2 2,
      w.toDistr=Lp.toTemperedDistributionCLM ℂ volume 2 u ∧
      ‖w‖ ≤ (1+‖normalization‖*‖hb.toLp b‖*‖hc.toLp c‖)*‖u‖+
        (‖normalization‖*‖hb.toLp b‖)*‖v‖ :=
  ⟨h2Representative hb hc u v,h2Representative_distribution hat hbt hct hab hb hc hP,
    h2Representative_norm hb hc u v⟩
