module

public import ANNS.ChapterIII.ToroidalCyclic

/-! # ANNS III.2.202. Passing between logarithmic summands and cyclic summands -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

def v (k : Index) : Lattice := (k,0)
def r (m : ℤ) : Lattice := (0,m)

@[simp] theorem vert (k : Index) : periods a θ (v k) = per k := by
  change per k + (0:ℤ) • _ = _
  rw [zero_smul,add_zero]

@[simp] theorem hori (n : ℤ) : periods a θ (r n) = n • generator a θ := by
  change per 0 + n • generator a θ = _
  rw [map_zero,zero_add]

theorem hori_one : periods a θ (r 1) = generator a θ := by rw [hori,one_smul]

theorem exp_periods (A : Windows a) (θ : ℝ) (x : E) (k : Lattice) :
    expPair (x + periods a θ k) = iterate a (phase θ) k.2 (expPair x) := by
  change expPair (x + (per _ + _)) = _
  rw [add_comm (per _),← add_assoc,exp_per,translate A θ]

def pull (A : Windows a) (θ : ℝ) (h : AnalyticOnNhd ℂ f Ω) : Summand (periods a θ) where
  value k x := sumOrbit a (phase θ) f k.2 (expPair x)
  hol k x := ((sum_analytic A (phase_norm θ) h k.2) _ (exp_mem x)).comp (exp_analytic x)
  add k l x := by rw [Prod.snd_add,sum_add A (phase_norm θ),exp_periods A θ]

theorem pull_vert (A : Windows a) (θ : ℝ) (h : AnalyticOnNhd ℂ f Ω) (k : Index) (x : E) :
    (pull A θ h).value (v k) x = 0 := sum_zero (a:=a) (u:=phase θ) (f:=f) (x:=expPair x)

theorem pull_one (A : Windows a) (θ : ℝ) (h : AnalyticOnNhd ℂ f Ω) (x : E) :
    (pull A θ h).value (r 1) x = f (expPair x) := sum_one (a:=a) (u:=phase θ) (f:=f) (x:=expPair x)

theorem descends (h : ∀ x, AnalyticAt ℂ f x) (e : ∀ x k,f (x + per k) = f x) :
    ∃ b : E → ℂ, AnalyticOnNhd ℂ b Ω ∧ ∀ x,b (expPair x) = f x := by
  let b := f ∘ logPair
  have l : b ∘ expPair = f := by
    ext1 x
    obtain ⟨k,hk⟩ := exp_eq.mp (exp_log (exp_mem x))
    change f (logPair (expPair x)) = _
    rw [hk,e]
  refine ⟨b,fun x hx => ?_,congrFun l⟩
  have h' : AnalyticAt ℂ b (expPair (logPair x)) := by rw [analytic_exp_iff,l]; exact h _
  rwa [exp_log hx] at h'

/-- Unique complex-linear interpolation on the two exponential periods. -/
def linearPart (c : Lattice →+ ℂ) : E →L[ℂ] ℂ :=
  (c (v (1,0)) / τ) • ContinuousLinearMap.fst ℂ ℂ ℂ +
  (c (v (0,1)) / τ) • ContinuousLinearMap.snd ℂ ℂ ℂ

theorem linear_vert (c : Lattice →+ ℂ) (k : Index) : linearPart c (per k) = c (v k) := by
  have h : v k = k.1 • v (1,0) + k.2 • v (0,1) := by
    simp [v,Prod.smul_mk,Prod.mk_add_mk]
  rw [h,map_add,map_zsmul,map_zsmul]
  change c (v (1,0)) / τ * (↑k.1 * τ) + c (v (0,1)) / τ * (↑k.2 * τ) = _
  rw [zsmul_eq_mul,zsmul_eq_mul]
  field_simp [τ_ne_zero]

end ANNS.ChapterIII.Kazama.Toroidal
