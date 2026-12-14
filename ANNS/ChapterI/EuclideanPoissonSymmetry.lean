module

public import ANNS.ChapterI.EuclideanPoissonInverse
public import ANNS.ChapterI.SchwartzL2Energy

/-! # Actual Schwartz formulas for the Euclidean Poisson inverse

The inverse sends Schwartz right-hand sides to the actual Schwartz Fourier
multiplier. Integration by parts proves symmetry of the differential operator
on these functions; no formal-symmetry hypothesis is introduced.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory Topology TemperedDistribution
open scoped SchwartzMap Laplacian

namespace ANNS.EuclideanLaplacian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def poissonSchwartz (f : 𝓢(E,F)) : 𝓢(E,F) := f+(((-(2*Real.pi)^2 : ℝ) : ℂ)⁻¹) • (Δ f)

def inverseSchwartz (f : 𝓢(E,F)) : 𝓢(E,F) :=
  SchwartzMap.fourierMultiplierCLM F (fun x : E ↦ (((1+‖x‖^2)^(-2/2 : ℝ) : ℝ) : ℂ)) f

omit [CompleteSpace F] in
theorem poissonSchwartz_distribution (f : 𝓢(E,F)) :
    besselPotential E F 2 (SchwartzMap.toTemperedDistributionCLM E F volume f)=
      SchwartzMap.toTemperedDistributionCLM E F volume (poissonSchwartz f) := by
  rw [EuclideanRegularity.bessel_two_laplacian]
  simp only [poissonSchwartz,map_add,map_smul,TemperedDistribution.laplacian_toTemperedDistributionCLM_eq]

theorem inverseSchwartz_distribution (f : 𝓢(E,F)) :
    besselPotential E F (-2) (SchwartzMap.toTemperedDistributionCLM E F volume f)=
      SchwartzMap.toTemperedDistributionCLM E F volume (inverseSchwartz f) :=
  fourierMultiplierCLM_toTemperedDistributionCLM_eq (by fun_prop) f

theorem inverse_toLp_schwartz (f : 𝓢(E,F)) : inverse (f.toLp 2 volume)=(inverseSchwartz f).toLp 2 volume := by
  apply (solution_eq_iff _ _).mpr
  simp only [Lp.toTemperedDistributionCLM_apply,Lp.toTemperedDistribution_toLp_eq]
  rw [← inverseSchwartz_distribution]
  simp

theorem poisson_inverseSchwartz_toLp (f : 𝓢(E,F)) :
    (poissonSchwartz (inverseSchwartz f)).toLp 2 volume=f.toLp 2 volume := by
  apply DistributionRealization.embedding_injective volume
  simp only [Lp.toTemperedDistributionCLM_apply,Lp.toTemperedDistribution_toLp_eq]
  rw [← poissonSchwartz_distribution,← inverseSchwartz_distribution]
  simp

omit [CompleteSpace F] in
theorem laplacian_schwartz_symmetric (f g : 𝓢(E,F)) :
    inner ℂ ((Δ f).toLp 2 volume) (g.toLp 2 volume)=
      inner ℂ (f.toLp 2 volume) ((Δ g).toLp 2 volume) := by
  simp only [SchwartzMap.inner_toL2_toL2_eq]
  exact (SchwartzMap.integral_bilinear_laplacian_right_eq_left f g SchwartzEnergy.innerBilinear).symm

omit [CompleteSpace F] in
theorem poissonSchwartz_symmetric (f g : 𝓢(E,F)) :
    inner ℂ ((poissonSchwartz f).toLp 2 volume) (g.toLp 2 volume)=
      inner ℂ (f.toLp 2 volume) ((poissonSchwartz g).toLp 2 volume) := by
  simp only [poissonSchwartz,← SchwartzMap.toLpCLM_apply (𝕜 := ℂ),map_add,map_smul,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right]
  simp only [SchwartzMap.toLpCLM_apply]
  rw [laplacian_schwartz_symmetric]
  simp only [map_inv₀,Complex.conj_ofReal]

theorem inverse_schwartz_symmetric (f g : 𝓢(E,F)) :
    inner ℂ (inverse (f.toLp 2 volume)) (g.toLp 2 volume)=
      inner ℂ (f.toLp 2 volume) (inverse (g.toLp 2 volume)) := by
  rw [inverse_toLp_schwartz,inverse_toLp_schwartz,
    ← poisson_inverseSchwartz_toLp f,← poisson_inverseSchwartz_toLp g]
  exact (poissonSchwartz_symmetric (inverseSchwartz f) (inverseSchwartz g)).symm

end ANNS.EuclideanLaplacian
