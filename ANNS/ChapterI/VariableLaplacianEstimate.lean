module

public import ANNS.ChapterI.VariableScalarLaplacian

/-! # I.8.29: an actual H2 estimate for variable scalar leading coefficients

For a(x) Delta + c(x), the maximal graph determines an explicit Bessel H2
representative. Its norm is bounded by the function and operator-output L2
norms, using only the L-infinity norms of the inverse principal coefficient
and the lower-order coefficient. The estimate itself is a conclusion.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Function MeasureTheory TemperedDistribution
open scoped SchwartzMap Laplacian

namespace ANNS.VariableScalarLaplacian
open BoundedDistributionMultipliers

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def laplacianOutput {b c : E → ℂ} (hb : MemLp b ⊤ volume) (hc : MemLp c ⊤ volume)
    (u v : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E) :=
  lp volume hb (v-lp volume hc u)

theorem laplacianOutput_distribution {a b c : E → ℂ}
    (hat : a.HasTemperateGrowth) (hbt : b.HasTemperateGrowth) (hct : c.HasTemperateGrowth)
    (hab : ∀ x,a x*b x=1) (hb : MemLp b ⊤ volume) (hc : MemLp c ⊤ volume)
    {u v : Lp F 2 (volume : Measure E)} (hP : (u,v) ∈ (maximal (F := F) a c).graph) :
    Lp.toTemperedDistributionCLM F volume 2 (laplacianOutput hb hc u v)=
      Δ (Lp.toTemperedDistributionCLM F volume 2 u) := by
  have he := eq_sub_of_add_eq ((maximal_graph a c u v).mp hP)
  simp only [laplacianOutput,lp_distribution volume hbt hb,map_sub,lp_distribution volume hct hc]
  rw [← map_sub,← he,inverse_cancel hat hbt hab]

def normalization : ℂ := (((-(2*Real.pi)^2 : ℝ) : ℂ)⁻¹)

def h2Representative {b c : E → ℂ} (hb : MemLp b ⊤ volume) (hc : MemLp c ⊤ volume)
    (u v : Lp F 2 (volume : Measure E)) : BesselPotentialSpace E F 2 2 :=
  BesselPotentialSpace.ofLp 2 (u+normalization • laplacianOutput hb hc u v)

theorem h2Representative_distribution {a b c : E → ℂ}
    (hat : a.HasTemperateGrowth) (hbt : b.HasTemperateGrowth) (hct : c.HasTemperateGrowth)
    (hab : ∀ x,a x*b x=1) (hb : MemLp b ⊤ volume) (hc : MemLp c ⊤ volume)
    {u v : Lp F 2 (volume : Measure E)} (hP : (u,v) ∈ (maximal (F := F) a c).graph) :
    (h2Representative hb hc u v).toDistr=Lp.toTemperedDistributionCLM F volume 2 u := by
  have he : Lp.toTemperedDistributionCLM F volume 2
      (u+normalization • laplacianOutput hb hc u v)=
      besselPotential E F 2 (Lp.toTemperedDistributionCLM F volume 2 u) := by
    rw [map_add,map_smul,laplacianOutput_distribution hat hbt hct hab hb hc hP,
      EuclideanRegularity.bessel_two_laplacian]
    rfl
  rw [h2Representative,BesselPotentialSpace.toDistr_ofLp]
  change besselPotential E F (-2) (Lp.toTemperedDistributionCLM F volume 2
    (u+normalization • laplacianOutput hb hc u v))=_
  rw [he]
  simp

omit [CompleteSpace F] in
theorem laplacianOutput_norm {b c : E → ℂ} (hb : MemLp b ⊤ volume) (hc : MemLp c ⊤ volume)
    (u v : Lp F 2 (volume : Measure E)) :
    ‖laplacianOutput hb hc u v‖ ≤ ‖hb.toLp b‖*(‖v‖+‖hc.toLp c‖*‖u‖) := by
  have hcu : ‖lp volume hc u‖ ≤ ‖hc.toLp c‖*‖u‖ := Lp.norm_smul_le _ _
  calc
    _ ≤ ‖hb.toLp b‖*‖v-lp volume hc u‖ := Lp.norm_smul_le _ _
    _ ≤ ‖hb.toLp b‖*(‖v‖+‖lp volume hc u‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hcu) (norm_nonneg _)

theorem h2Representative_norm {b c : E → ℂ} (hb : MemLp b ⊤ volume) (hc : MemLp c ⊤ volume)
    (u v : Lp F 2 (volume : Measure E)) :
    ‖h2Representative hb hc u v‖ ≤
      (1+‖normalization‖*‖hb.toLp b‖*‖hc.toLp c‖)*‖u‖+
        (‖normalization‖*‖hb.toLp b‖)*‖v‖ := by
  rw [← BesselPotentialSpace.norm_toLp_eq,h2Representative,BesselPotentialSpace.toLp_ofLp]
  calc
    _ ≤ ‖u‖+‖normalization • laplacianOutput hb hc u v‖ := norm_add_le _ _
    _ = ‖u‖+‖normalization‖*‖laplacianOutput hb hc u v‖ := by rw [norm_smul]
    _ ≤ ‖u‖+‖normalization‖*(‖hb.toLp b‖*(‖v‖+‖hc.toLp c‖*‖u‖)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (laplacianOutput_norm hb hc u v) (norm_nonneg _))
    _ = _ := by ring

end ANNS.VariableScalarLaplacian
