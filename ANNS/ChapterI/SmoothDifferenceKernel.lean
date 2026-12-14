module

public import ANNS.ChapterI.SmoothDifference
public import Mathlib.RingTheory.Polynomial.Basic

/-! # Exercise I.6. An explicit polynomial subspace in the smooth kernel -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

open Metric Complex
open ANNS.AnnularCauchy
open scoped ContDiff
namespace ANNS.SphereDifference

variable {r R : ℝ}

def polynomialBump (hr : 0<r) : ContDiffBump (0:ℂ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩

theorem smooth_poly (p : Polynomial ℂ) : ContDiff ℝ ∞ (fun z ↦ p.eval (z:ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    fun_prop

def polynomialSubspace (hr : 0<r) (R : ℝ) :
    Polynomial ℂ →ₗ[ℂ] LinearMap.ker (delta .smooth hr R) where
  toFun p := ⟨(sec (k:=.smooth) (fun z ↦ cut (polynomialBump hr) z*p.eval (z:ℂ))
    (fun _ _ ↦ ((cut_smooth _).mul (smooth_poly p)).contDiffAt),0),by
      rw [mem_ker]
      intro z
      change cut (polynomialBump hr) z*p.eval (z:ℂ)=0
      rw [cut_zero (polynomialBump hr) z.property.1,zero_mul]⟩
  map_add' p q := by
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (funext fun z ↦ ?_)) (zero_add _).symm
    change cut (polynomialBump hr) z * (p+q).eval (z:ℂ)= cut (polynomialBump hr) z * p.eval (z:ℂ) + cut (polynomialBump hr) z * q.eval (z:ℂ)
    rw [Polynomial.eval_add,mul_add]
  map_smul' c p := by
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (funext fun z ↦ ?_)) (smul_zero _).symm
    change cut (polynomialBump hr) z * (c • p).eval (z:ℂ)=c • (cut (polynomialBump hr) z * p.eval (z:ℂ))
    rw [Polynomial.eval_smul,smul_eq_mul,smul_eq_mul]
    ring

theorem polynomialSubspace_injective (hr : 0<r) (h : r<R) :
    Injective (polynomialSubspace hr R) := by
  intro p q he
  apply Polynomial.eq_of_infinite_eval_eq
  apply (infinite_of_mem_nhds (0:ℂ) (ball_mem_nhds _ (half_pos hr))).mono
  intro z hz
  have hu : z ∈ ball (0:ℂ) R := ball_subset_ball ((half_lt_self hr).trans h).le hz
  have hv := congrArg (fun v : LinearMap.ker (delta .smooth hr R) ↦ v.val.1.val ⟨z,hu⟩) he
  change cut (polynomialBump hr) z * p.eval (z:ℂ)=cut (polynomialBump hr) z * q.eval (z:ℂ) at hv
  rw [mem_ball,dist_zero_right] at hz
  rwa [cut_one (polynomialBump hr) hz,one_mul,one_mul] at hv

theorem smooth_infinite (hr : 0<r) (h : r<R) :
    ¬FiniteDimensional ℂ (LinearMap.ker (delta .smooth hr R)) := by
  intro hd
  have hp := FiniteDimensional.of_injective (K:=ℂ) (V:=Polynomial ℂ) (V₂:=↥(LinearMap.ker (delta .smooth hr R)))
    (polynomialSubspace hr R) (polynomialSubspace_injective hr h)
  exact Polynomial.not_finite (R:=ℂ) hp

theorem sphere_smooth_infinite : ¬FiniteDimensional ℂ (globalSpace .smooth) := by
  intro hd
  exact smooth_infinite (r:=1) (R:=2) (by norm_num) (by norm_num)
    (kernelEquiv .smooth (by norm_num) (by norm_num)).finiteDimensional

end ANNS.SphereDifference
