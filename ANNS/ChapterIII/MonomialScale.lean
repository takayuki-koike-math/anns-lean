module

public import ANNS.ChapterIII.ComplexTangent
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Constructions

/-! # ANNS III.2.57. Scaling one coordinate in a monomial chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Gradient

open ComplexTangent Filter Set
open scoped Topology NNReal Classical

variable {n m k : ℕ}

namespace Monomial

variable (p : Fin n → ℕ) (z : H n) (j : Fin n)

def value (p : Fin n → ℕ) (z : H n) : ℂ := ∏ i, z i ^ p i

def step (z : H n) (j : Fin n) : H n := Pi.single j (z j)

theorem norm_step : ‖step z j‖ ≤ ‖z j‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  by_cases h : i = j <;> simp [step,h]

theorem scale (t : ℂ) : value p (z + t • step z j) = value p z * (1+t)^p j := by
  let u : Fin n → ℂ := fun i ↦ if i = j then (1+t)^p j else 1
  have hu : ∏ i, u i = (1+t)^p j := by simp [u]
  rw [value,value,← hu,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases h : i = j
  · subst i
    simp only [u,step,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,
      ite_true,← mul_pow]
    ring
  simp [u,step,h]

theorem line (v : H n) : HasDerivAt (fun t : ℂ ↦ z + t • v) v 0 := by
  simpa only [one_smul] using!
    ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add z

theorem direction {u F : H n → ℂ} (hu : DifferentiableAt ℂ u z)
    (hf : DifferentiableAt ℂ F z)
    (h : ∀ᶠ x in 𝓝 z, F x = u x * value p x) :
    fderiv ℂ F z (step z j) =
      (fderiv ℂ u z (step z j) + u z * p j) * value p z := by
  let g := fun t : ℂ ↦ z + t • step z j
  have hg : g 0 = z := by simp [g]
  have hd : HasDerivAt g (step z j) 0 := line z _
  have hu' := hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hg.symm
  have hf' := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hg.symm
  have hp : HasDerivAt (fun t : ℂ ↦ (1+t)^p j) (p j : ℂ) 0 := by
    simpa using HasDerivAt.fun_pow ((hasDerivAt_id' (0 : ℂ)).const_add 1) (p j)
  have he : (F ∘ g) =ᶠ[𝓝 0] (fun t ↦ u (g t) * (value p z * (1+t)^p j)) := by
    have ht : Tendsto g (𝓝 0) (𝓝 z) := hg ▸ hd.continuousAt
    filter_upwards [ht.eventually h] with t ht'
    exact ht'.trans (congrArg (u (g t) * ·) (scale p z j t))
  have h' := ((HasDerivAt.mul hu' (hp.const_mul (value p z))).congr_of_eventuallyEq he)
  rw [hf'.unique h']
  simp only [Function.comp_apply,hg,add_zero,one_pow,mul_one]
  ring

end Monomial

end ANNS.ChapterIII.Gradient
