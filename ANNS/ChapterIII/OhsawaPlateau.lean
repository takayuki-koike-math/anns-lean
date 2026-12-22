module

public import ANNS.ChapterIII.ExhaustionCutoff
public import ANNS.ChapterIII.LeviScalar
public import ANNS.ChapterIII.LeviMonotone
public import ANNS.ChapterIII.SmoothOnWindow

/-! # ANNS III.2.194. Regularizing the logarithmic weight with a constant, preserving semipositivity. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1630000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Function Filter ComplexTangent Plurisubharmonic Plurisubharmonic.Strict
open scoped Topology ContDiff ComplexOrder ComplexConjugate
open ANNS.RegularizedMax ComplexGeometry.AnalyticGeometry.Exhaustion
variable {n : ℕ} {x : H n} {f : H n → ℝ} {t a δ : ℝ}

def kernel : Kernel 1 := standardProfile.toKernel one_pos

def rise (a t : ℝ) := kernel.regularized (0,t + threshold a)

theorem rise_smooth (a : ℝ) : ContDiff ℝ ∞ (rise a) :=
  kernel.contDiff_regularized.comp (contDiff_const.prodMk (contDiff_id.add contDiff_const))

theorem rise_mono (a : ℝ) : Monotone (rise a) :=
  fun _ _ h => kernel.monotone_regularized ⟨le_rfl,add_le_add_left h _⟩

theorem rise_convex (a : ℝ) : ConvexOn ℝ univ (rise a) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv huv
  have h := kernel.convexOn_regularized.2 (x:=(0,x + threshold a))
    (y:=(0,y + threshold a)) trivial trivial hu hv huv
  have e : u • ((0:ℝ),x + threshold a) + v • ((0:ℝ),y + threshold a) =
      (0,u • x + v • y + threshold a) := by
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
    · ring
    linear_combination threshold a * huv
  rwa [e] at h

theorem rise_levi (a : ℝ) (d : ContDiffAt ℝ 2 f x) (h : (matrix f x).PosSemidef) :
    (matrix (rise a ∘ f) x).PosSemidef := by
  have e := (rise_smooth a).differentiable (by simp)
  have c := (rise_convex a).monotoneOn_deriv fun z _ => e z
  rw [Chain.scalar_matrix d ((rise_smooth a).contDiffAt.of_le (by simp))]
  exact (h.smul (Chain.monotone_deriv isOpen_univ ((rise_mono a).monotoneOn _) (mem_univ _))).add
    ((Chain.rankOne_nonneg _ _).smul (Chain.monotone_deriv isOpen_univ c (mem_univ _)))

theorem translate_upper (a : ℝ) (p : 0 < t) :
    -Real.log t + upperLog kernel a t = rise a (-Real.log t) := by
  have e := kernel.regularized_add (Real.log t,threshold a) (-Real.log t)
  have h : (Real.log t,threshold a) + (-Real.log t,-Real.log t) =
      (0,-Real.log t + threshold a) := by ext <;> simp [add_comm]
  rw [h] at e
  rw [upperLog,ite_eq_left p,rise,e,add_comm]

theorem upper_unit (p : 0 < a) (h : a/2 ≤ t) :
    Real.exp (-upperLog kernel a t) * t = 1 := by
  rw [upper_far _ p h,Real.exp_neg,Real.exp_log ((half_pos p).trans_le h),
    inv_mul_cancel₀ ((half_pos p).trans_le h).ne']

theorem small_range (p : 0 < a) : Real.exp (threshold a - 3) < a/2 := by
  rw [← Real.lt_log_iff_exp_lt (half_pos p),threshold]
  linarith

theorem upper_contract (h : t < Real.exp (threshold a - 3)) :
    Real.exp (-upperLog kernel a t) * t < 1 := by
  rw [upper_small _ a h,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _),mul_one]
  exact h.trans (Real.exp_lt_exp.mpr (by linarith))

end ANNS.ChapterIII.Ohsawa
