module

public import ANNS.ChapterIII.PerezExteriorEstimates
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # ANNS III.3.28–30. Non-tangential approach along exterior radii -/

@[expose] public section
noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

/-- The non-tangential approach condition on p. 583. -/
def Angular (y : Circle) (s : ℕ → ℂ) : Prop :=
  Tendsto s atTop (𝓝 (y : ℂ)) ∧ ∃ C : ℝ, 1 < C ∧
    ∀ᶠ i in atTop, 1 < ‖s i‖ ∧ dist (s i) y ≤ C * (‖s i‖ - 1)

def radius (i : ℕ) : ℝ := 1 + 1 / ((i : ℝ) + 1)

def radial (y : Circle) (i : ℕ) : ℂ := (radius i : ℂ) * (y : ℂ)

theorem radius_lt (i : ℕ) : 1 < radius i := by
  unfold radius
  exact lt_add_of_pos_right _ (by positivity)

theorem norm_radial (y : Circle) (i : ℕ) : ‖radial y i‖ = radius i := by
  rw [radial,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans (radius_lt i))]

theorem radial_eq (y : Circle) (i : ℕ) : dist (radial y i) y = ‖radial y i‖ - 1 := by
  rw [dist_eq_norm,norm_radial,radial,← sub_one_mul,norm_mul,Circle.norm_coe,mul_one,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr (radius_lt i))]

theorem radial_angular (y : Circle) : Angular y (radial y) := by
  constructor
  · have hr : Tendsto radius atTop (𝓝 1) := by
      simpa only [add_zero] using! tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1:ℝ)
    simpa only [Complex.ofReal_one,one_mul] using!
      ((Complex.continuous_ofReal.tendsto _).comp hr).mul_const (y : ℂ)
  · refine ⟨2,one_lt_two,Eventually.of_forall fun i => ?_⟩
    rw [radial_eq,norm_radial]
    exact ⟨radius_lt i,le_mul_of_one_le_left (sub_nonneg.mpr (radius_lt i).le)
      one_le_two⟩

/-- For the distinguished radial sequence, the approximating maps are
continuous, so their measurability is not an extra input to III.3.29. -/
theorem continuous_radial_image {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
    (hh : Exterior K h) (i : ℕ) : Continuous fun y : Circle => h (radial y i) := by
  have hc : Continuous fun y : Circle => radial y i := by unfold radial; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro y
  have hm : radial y i ∈ h.source := by rw [hh.source_iff,norm_radial]; exact radius_lt i
  have ha := (h.continuousAt hm).comp (f := fun z : Circle => radial z i) (hc.continuousAt (x := y))
  exact ha

def project (w : ℂ) : ℂ := w / (‖w‖ : ℂ)

theorem project_norm {w : ℂ} (hw : 1 < ‖w‖) : ‖project w‖ = 1 := by
  rw [project,norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    div_self (zero_lt_one.trans hw).ne']

theorem project_dist {w : ℂ} (hw : 1 < ‖w‖) : dist w (project w) = ‖w‖ - 1 := by
  have hn := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hw).ne'
  have he : w - project w = ((‖w‖ - 1 : ℝ) : ℂ) * project w := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_one_mul]
    congr 1
    exact (mul_div_cancel₀ w hn).symm
  rw [dist_eq_norm,he,norm_mul,project_norm hw,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hw)]

theorem tendsto_project {y : Circle} {s : ℕ → ℂ} (ht : Tendsto s atTop (𝓝 (y : ℂ))) :
    Tendsto (fun i => project (s i)) atTop (𝓝 (y : ℂ)) := by
  have hh := ht.div ((Complex.continuous_ofReal.tendsto _).comp ht.norm)
    (by rw [Circle.norm_coe,Complex.ofReal_one];exact one_ne_zero)
  simpa only [Circle.norm_coe, Complex.ofReal_one,div_one] using! hh

end ANNS.ChapterIII.Dynamics.Perez