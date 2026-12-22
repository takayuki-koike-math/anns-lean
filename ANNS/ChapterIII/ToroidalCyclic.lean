module

public import ANNS.ChapterIII.ToroidalOrbits

/-! # ANNS III.2.202. Holomorphic cyclic summands on the punctured product -/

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

variable {u : ℂ} (A : Windows a) (hu : ‖u‖ = 1)

include A hu in
theorem iter_star (k : ℤ) (hx : x ∈ Ω) : iterate a u k x ∈ Ω :=
  ⟨mul_ne_zero (zpow_ne_zero k A.nz) hx.1,
    mul_ne_zero (zpow_ne_zero k (norm_ne_zero_iff.mp (hu ▸ one_ne_zero))) hx.2⟩

theorem iter_analytic (k : ℤ) (x : E) : AnalyticAt ℂ (iterate a u k) x :=
  Suspension.iter_analytic a u k x

def sumOrbit (a u : ℂ) (f : E → ℂ) (n : ℤ) (x : E) := along (fun i => f (iterate a u i x)) n

@[simp] theorem sum_zero : sumOrbit a u f 0 x = 0 := along_zero _

theorem sum_one : sumOrbit a u f 1 x = f x := by
  unfold sumOrbit
  rw [show (1:ℤ) = 0+1 from rfl,along_next,along_zero,zero_add,iter_zero]

include A hu in
theorem sum_add (k l : ℤ) (x : E) :
    sumOrbit a u f (k + l) x = sumOrbit a u f k (iterate a u l x) + sumOrbit a u f l x := by
  unfold sumOrbit
  rw [along_shift]
  simp only [iter_comp A hu]

include A hu in
theorem sum_analytic (h : AnalyticOnNhd ℂ f Ω) (n : ℤ) : AnalyticOnNhd ℂ (sumOrbit a u f n) Ω :=
  fun x hx => along_analytic (fun i z => f (iterate a u i z))
    (fun i => (h _ (iter_star A hu i hx)).comp (iter_analytic i x)) n

/-- Cyclic cohomology in logarithm-free coordinates. -/
def Reduced (a u : ℂ) (f : E → ℂ) : Prop :=
  ∃ (F : E → ℂ) (c : ℂ), AnalyticOnNhd ℂ F Ω ∧
    ∀ x ∈ Ω, f x = F (twist a u x) - F x + c

def Solvable (a u : ℂ) : Prop := ∀ f : E → ℂ, AnalyticOnNhd ℂ f Ω → Reduced a u f

include A hu in
theorem iter_coboundary {c : ℂ} (h : ∀ x ∈ Ω, f x = g (twist a u x) - g x + c)
    (n : ℤ) (hx : x ∈ Ω) :
    sumOrbit a u f n x = g (iterate a u n x) - g x + n • c := by
  induction n using by_step with
  | p => rw [sum_zero,iter_zero,sub_self,zero_smul,add_zero]
  | e m =>
    rw [add_comm m,sum_add A hu,sum_one,h _ (iter_star A hu m hx),
      ← iter_comp A hu,iter_one,add_smul,one_smul]
    constructor <;> intro e <;> linear_combination e

end ANNS.ChapterIII.Kazama.Toroidal
