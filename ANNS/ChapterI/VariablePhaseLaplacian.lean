module

public import ANNS.ChapterI.VariableScalarLaplacian

/-! # A concrete nonconstant principal coefficient

The coefficient exp(i*l(x)) and its inverse are smooth, bounded by one and
temperate for every real continuous linear functional l. Thus the variable
principal-coefficient domain theorem applies with no unspecified multiplier
or inverse hypotheses, in arbitrary dimension and with Hilbert fibers.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function MeasureTheory TemperedDistribution
open scoped SchwartzMap

namespace ANNS.VariableScalarLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def phase (l : E →L[ℝ] ℝ) (x : E) : ℂ := Complex.exp ((l x : ℂ)*Complex.I)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem phase_temperate (l : E →L[ℝ] ℝ) : (phase l).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_exp_mul_I.comp l.hasTemperateGrowth

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem phase_norm (l : E →L[ℝ] ℝ) (x : E) : ‖phase l x‖=1 := by
  simp [phase,Complex.norm_exp]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem phase_inverse (l : E →L[ℝ] ℝ) (x : E) : phase l x*phase (-l) x=1 := by
  simp only [phase,neg_apply,Complex.ofReal_neg,neg_mul]
  rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero]

theorem phase_memLp_top (l : E →L[ℝ] ℝ) : MemLp (phase l) ⊤ volume :=
  memLp_top_of_bound (phase_temperate l).1.continuous.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun x ↦ (phase_norm l x).le))

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem phase_maximal_domain (l : E →L[ℝ] ℝ) (u : Lp F 2 (volume : Measure E)) :
    u ∈ (maximal (F := F) (phase l) 0).domain ↔
      MemSobolev 2 2 (Lp.toTemperedDistributionCLM F volume 2 u) :=
  maximal_domain (phase_temperate l) (phase_temperate (-l))
    (by change (fun _ : E ↦ (0 : ℂ)).HasTemperateGrowth; fun_prop)
    (phase_inverse l) (phase_memLp_top l) (phase_memLp_top (-l)) MemLp.zero u

end ANNS.VariableScalarLaplacian
