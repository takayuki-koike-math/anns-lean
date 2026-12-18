module

public import Oka.HyperComputes
public import Mathlib.CategoryTheory.Abelian.Exact

/-! The cycle short exact sequences of an acyclic cochain complex. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated CochainComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : CochainComplex C ℤ)

abbrev cycleObj (i : ℤ) := kernel (K.d i (i+1))

abbrev enter (i : ℤ) : cycleObj K i ⟶ K.X i := kernel.ι _

abbrev project (i : ℤ) : K.X i ⟶ cycleObj K (i+1) :=
  kernel.lift _ (K.d i (i+1)) (K.d_comp_d ..)

@[simp, reassoc]
theorem project_enter (i : ℤ) : project K i ≫ enter K (i+1) = K.d i (i+1) := kernel.lift_ι ..

def step (i : ℤ) : ShortComplex C :=
  ShortComplex.mk (enter K i) (project K i) (by
    rw [← cancel_mono (enter K (i+1)),assoc,zero_comp,project_enter]
    exact kernel.condition _)

theorem step_exact (e : K.Acyclic) (i : ℤ) : (step K i).ShortExact where
  mono_f := inferInstanceAs (Mono (enter K i))
  epi_g := ((K.exactAt_iff' i (i+1) (i+1+1) (by simp) (by simp)).mp
    (e (i+1))).epi_kernelLift
  exact := by
    let T := ShortComplex.mk (enter K i) (K.d i (i+1)) (kernel.condition _)
    let u := ShortComplex.homMk (S₁ := step K i) (S₂ := T)
      (𝟙 _) (𝟙 _) (enter K (i+1)) (by simp [T,step]) (by simp [T,step])
    have : Epi u.τ₁ := inferInstanceAs (Epi (𝟙 (cycleObj K i)))
    have : IsIso u.τ₂ := inferInstanceAs (IsIso (𝟙 (K.X i)))
    have : Mono u.τ₃ := inferInstanceAs (Mono (enter K (i+1)))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono u).mpr
      (ShortComplex.exact_kernel _)
end Oka.Grauert.Hyper
