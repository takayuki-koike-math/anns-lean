module

public import ANNS.ChapterI.MatrixLaplacianEstimate
public import ANNS.ChapterI.VariablePhaseLaplacian

/-! # A concrete coupled, variable principal matrix

The two by two principal matrix has rows `(exp(i*l(x)), 1)` and `(0, 1)`.
Its inverse, boundedness and multiplier properties are proved explicitly.
The maximal domain theorem therefore applies without any analytic input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function MeasureTheory TemperedDistribution
open scoped SchwartzMap

namespace ANNS.CoupledPhaseLaplacian
open VariableScalarLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def principal (l : E →L[ℝ] ℝ) (x : E) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![phase l x,1; 0,1]

def inverse (l : E →L[ℝ] ℝ) (x : E) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![phase (-l) x,-phase (-l) x; 0,1]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inverse_principal (l : E →L[ℝ] ℝ) (x : E) : inverse l x*principal l x=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [principal,inverse,Matrix.mul_apply,Fin.sum_univ_two,← mul_comm (phase l x),phase_inverse]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem principal_temperate (l : E →L[ℝ] ℝ) (i j : Fin 2) :
    (fun x ↦ principal l x i j).HasTemperateGrowth := by
  fin_cases i <;> fin_cases j
  · exact phase_temperate l
  · change (fun _ : E ↦ (1 : ℂ)).HasTemperateGrowth
    fun_prop
  · change (fun _ : E ↦ (0 : ℂ)).HasTemperateGrowth
    fun_prop
  · change (fun _ : E ↦ (1 : ℂ)).HasTemperateGrowth
    fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inverse_temperate (l : E →L[ℝ] ℝ) (i j : Fin 2) :
    (fun x ↦ inverse l x i j).HasTemperateGrowth := by
  fin_cases i <;> fin_cases j
  · exact phase_temperate (-l)
  · exact (phase_temperate (-l)).neg
  · change (fun _ : E ↦ (0 : ℂ)).HasTemperateGrowth
    fun_prop
  · change (fun _ : E ↦ (1 : ℂ)).HasTemperateGrowth
    fun_prop

theorem principal_memLp_top (l : E →L[ℝ] ℝ) (i j : Fin 2) :
    MemLp (fun x ↦ principal l x i j) ⊤ volume := by
  apply memLp_top_of_bound (principal_temperate l i j).1.continuous.aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro x
  fin_cases i <;> fin_cases j <;> simp [principal,phase_norm]

theorem inverse_memLp_top (l : E →L[ℝ] ℝ) (i j : Fin 2) :
    MemLp (fun x ↦ inverse l x i j) ⊤ volume := by
  apply memLp_top_of_bound (inverse_temperate l i j).1.continuous.aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro x
  fin_cases i <;> fin_cases j <;> simp [inverse,phase_norm]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem maximal_domain (l : E →L[ℝ] ℝ) (u : Fin 2 → Lp F 2 (volume : Measure E)) :
    u ∈ (MatrixPrincipalLaplacian.maximal (principal l) 0).domain ↔
      ∀ i,MemSobolev 2 2 (Lp.toTemperedDistributionCLM F volume 2 (u i)) :=
  MatrixPrincipalLaplacian.maximal_domain (principal l) (inverse l) 0
    (principal_temperate l) (inverse_temperate l)
    (fun _ _ ↦ by change (fun _ : E ↦ (0 : ℂ)).HasTemperateGrowth; fun_prop)
    (inverse_principal l) (principal_memLp_top l) (inverse_memLp_top l)
    (fun _ _ ↦ MemLp.zero) u

end ANNS.CoupledPhaseLaplacian
