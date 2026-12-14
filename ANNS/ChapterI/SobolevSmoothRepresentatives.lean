module

public import ANNS.ChapterI.DistributionRepresentativeEquality
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! # Continuous and smooth representatives of Euclidean Sobolev distributions

The representative is a single inverse Fourier integral. Higher Sobolev
orders yield all its Fourier moments, so smoothness does not rely on choosing
unrelated representatives at different orders. This is the final global
embedding step used by the local regularity argument of ANNS I.8.37.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap FourierTransform BoundedContinuousFunction ContDiff

namespace ANNS.FourierRegularity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem sobolev_continuous_representative {u : 𝓢'(E,F)} {s : ℝ}
    (hs : (Module.finrank ℝ E : ℝ) < 2*s) (hu : MemSobolev s 2 u) :
    ∃ f : E →ᵇ F,boundedDistribution f=u := by
  obtain ⟨v,hv⟩ := hu.fourier_memL1 hs
  exact ⟨inverseContinuous v,continuous_representative_of_fourier_l1 v hv⟩

theorem fourier_moment_integrable {u : 𝓢'(E,F)}
    (hu : ∀ m : ℕ,MemSobolev (m : ℝ) 2 u)
    (f : Lp F 1 (volume : Measure E)) (hf : 𝓕 u=(f : 𝓢'(E,F))) (k : ℕ) :
    Integrable (fun x : E ↦ ‖x‖^k*‖f x‖) volume := by
  let s : ℝ := Module.finrank ℝ E+1
  have hs : (Module.finrank ℝ E : ℝ) < 2*s := by
    dsimp [s]
    have hd := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  have hB : MemSobolev s 2 (besselPotential E F (2*(k : ℝ)) u) := by
    rw [memSobolev_besselPotential_iff]
    convert hu (2*k+Module.finrank ℝ E+1) using 1
    simp [s,Nat.cast_add,Nat.cast_mul,add_assoc]
  obtain ⟨g,hg⟩ := hB.fourier_memL1 hs
  let a : E → ℂ := fun x ↦ ((1+‖x‖^2)^k : ℝ)
  have ha : a.HasTemperateGrowth := by dsimp [a]; fun_prop
  have he : smulLeftCLM F a (f : 𝓢'(E,F))=(g : 𝓢'(E,F)) := by
    rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply,hf] at hg
    simpa [a] using hg
  have hi : Integrable (fun x ↦ a x • f x) volume :=
    (L1.integrable_coeFn g).congr (multiplier_ae_eq_of_distribution a ha f g he).symm
  apply hi.norm.mono' ((continuous_norm.pow k).aestronglyMeasurable.mul
    (Lp.memLp f).aestronglyMeasurable.norm)
  filter_upwards with x
  have hbase : ‖x‖ ≤ 1+‖x‖^2 := by nlinarith [sq_nonneg (‖x‖-1)]
  have ha0 : 0 ≤ (1+‖x‖^2)^k := by positivity
  change ‖‖x‖^k*‖f x‖‖ ≤ ‖a x • f x‖
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  change ‖x‖^k*‖f x‖ ≤ ‖(((1+‖x‖^2)^k : ℝ) : ℂ)‖*‖f x‖
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha0]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) hbase k) (norm_nonneg _)

omit [CompleteSpace F] in
theorem inverseContinuous_smooth (f : Lp F 1 (volume : Measure E))
    (hf : ∀ k : ℕ,Integrable (fun x : E ↦ ‖x‖^k*‖f x‖) volume) :
    ContDiff ℝ ∞ (inverseContinuous f : E → F) := by
  have h := Real.contDiff_fourier (N := ⊤) (fun k _ ↦ hf k)
  exact h.comp contDiff_neg

theorem all_sobolev_smooth_representative {u : 𝓢'(E,F)}
    (hu : ∀ m : ℕ,MemSobolev (m : ℝ) 2 u) :
    ∃ f : E →ᵇ F,ContDiff ℝ ∞ (f : E → F) ∧ boundedDistribution f=u := by
  have hs : (Module.finrank ℝ E : ℝ) < 2*((Module.finrank ℝ E : ℝ)+1) := by
    have hd := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)
    linarith
  obtain ⟨v,hv⟩ := (hu (Module.finrank ℝ E+1)).fourier_memL1 (by simpa using hs)
  exact ⟨inverseContinuous v,inverseContinuous_smooth v (fourier_moment_integrable hu v hv),
    continuous_representative_of_fourier_l1 v hv⟩

theorem lp_all_sobolev_smooth_representative {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Lp F p (volume : Measure E))
    (hu : ∀ m : ℕ,MemSobolev (m : ℝ) 2 (u : 𝓢'(E,F))) :
    ∃ f : E →ᵇ F,ContDiff ℝ ∞ (f : E → F) ∧ (f : E → F)=ᵐ[volume] u := by
  obtain ⟨f,hs,hf⟩ := all_sobolev_smooth_representative hu
  exact ⟨f,hs,bounded_ae_eq_of_distribution f u hf⟩

end ANNS.FourierRegularity
