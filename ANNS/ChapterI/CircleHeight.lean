module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic

/-! # The two polar coordinate expressions of circle height, ANNS I.8.9

The derivatives are calculated from the actual functions ±sqrt(1-x²).
The global sublevel-set and cell-attachment assertions are separate work.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology ContDiff

namespace ANNS.CircleHeight

def upper (x : ℝ) : ℝ := Real.sqrt (1-x^2)
def lower (x : ℝ) : ℝ := -upper x

theorem radicand_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < 1-x^2 := by
  nlinarith [hx.1,hx.2]

theorem upper_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < upper x :=
  Real.sqrt_pos.mpr (radicand_pos hx)

theorem upper_sq {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : upper x ^ 2 = 1-x^2 :=
  Real.sq_sqrt (le_of_lt (radicand_pos hx))

theorem upper_on_circle {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : x^2+upper x^2=1 := by
  rw [upper_sq hx]
  ring

theorem lower_on_circle {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : x^2+lower x^2=1 := by
  simpa [lower] using upper_on_circle hx

theorem hasDerivAt_upper {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt upper (-x/upper x) x := by
  have h := ((hasDerivAt_id x).pow 2).const_sub 1
  have hs := h.sqrt (ne_of_gt (radicand_pos hx))
  convert hs using 1
  · rfl
  · dsimp [upper]
    ring

theorem hasDerivAt_lower {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt lower (x/upper x) x := by
  change HasDerivAt (-upper) (x/upper x) x
  convert (hasDerivAt_upper hx).neg using 1
  ring

theorem deriv_upper {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : deriv upper x = -x/upper x :=
  (hasDerivAt_upper hx).deriv

theorem deriv_lower {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : deriv lower x = x/upper x :=
  (hasDerivAt_lower hx).deriv

theorem hasDerivAt_slope {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun u ↦ u/upper u) (1/upper x^3) x := by
  have h := (hasDerivAt_id x).div (hasDerivAt_upper hx) (ne_of_gt (upper_pos hx))
  convert h using 1
  · rfl
  · simp only [one_mul,id_eq]
    have hz := ne_of_gt (upper_pos hx)
    have hsq := upper_sq hx
    field_simp [hz]
    nlinarith [hsq]

theorem hasDerivAt_deriv_lower {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv lower) (1/upper x^3) x :=
  (hasDerivAt_slope hx).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) (fun _ hu ↦ deriv_lower hu))

theorem hasDerivAt_deriv_upper {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv upper) (-(1/upper x^3)) x := by
  apply (hasDerivAt_slope hx).neg.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
  change deriv upper u = -(u/upper u)
  simpa only [neg_div] using deriv_upper hu

theorem lower_critical_iff {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    deriv lower x=0 ↔ x=0 := by
  rw [deriv_lower hx,div_eq_zero_iff]
  simp [ne_of_gt (upper_pos hx)]

theorem upper_critical_iff {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    deriv upper x=0 ↔ x=0 := by
  rw [deriv_upper hx,div_eq_zero_iff]
  simp [ne_of_gt (upper_pos hx)]

theorem lower_at_zero : lower 0 = -1 ∧ deriv lower 0=0 ∧ deriv (deriv lower) 0=1 := by
  have hx : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  simp [lower,upper,deriv_lower hx,(hasDerivAt_deriv_lower hx).deriv]

theorem upper_at_zero : upper 0 = 1 ∧ deriv upper 0=0 ∧ deriv (deriv upper) 0 = -1 := by
  have hx : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  simp [upper,deriv_upper hx,(hasDerivAt_deriv_upper hx).deriv]

end ANNS.CircleHeight
