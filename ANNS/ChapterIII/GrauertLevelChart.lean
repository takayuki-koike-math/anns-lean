module

public import ANNS.ChapterIII.GrauertPotential
public import ANNS.ChapterIII.LeviLeafConstant

/-! # ANNS III.2.190. The real-analytic defining function and horizontal subspace of the model level sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1720000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GrauertTorus

open ComplexTangent ComplexGeometry Set Filter Function ANNS
open scoped Topology ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
variable {θ a b c : ℝ}
open Hypersurface Defining LeviLeaf Plurisubharmonic.Chain Jet
variable {z : H 2} {x : T}

def cut (c : ℝ) (u : H 2) : ℝ := axis u - c

theorem cut_analytic (c : ℝ) (u : H 2) : AnalyticAt ℝ (cut c) u :=
  (axis.analyticAt u).sub analyticAt_const

theorem cut_diff (c : ℝ) (u : H 2) : fderiv ℝ (cut c) u = axis :=
  (axis.hasFDerivAt.sub_const c).fderiv

theorem cut_regular (c : ℝ) (u : H 2) : fderiv ℝ (cut c) u ≠ 0 := by
  rw [cut_diff]
  intro h
  have e : (1 : ℝ) = 0 := DFunLike.congr_fun h (pair 1 0)
  exact one_ne_zero e

theorem cut_horizontal (c : ℝ) (u v : H 2) : v ∈ tangent (cut c) u ↔ v 0 = 0 := by
  rw [formula_102 (cut_analytic c u).differentiableAt,cut_diff]
  change ((v 0).re = 0 ∧ (Complex.I * v 0).re = 0) ↔ v 0 = 0
  simp [Complex.ext_iff]

theorem cut_second (c : ℝ) (u v w : H 2) : sndD (cut c) u v w = 0 := by
  simp [sndD,show fderiv ℝ (cut c) = fun _ => axis from funext (cut_diff c)]

theorem cut_flat (c : ℝ) (u : H 2) : FlatAt (cut c) u := by
  intro v _ w _
  rw [mixed (cut_analytic c u).contDiffAt]
  simp [cut_second,four]

theorem projection_level (θ : ℝ) (h : axis z = c) :
    ∀ᶠ u in 𝓝 z, πθ θ u ∈ level c ↔ cut c u = 0 := by
  have i : axis z ∈ Ioo (c-1/2) (c-1/2+1) := by rw [h];constructor <;> linarith
  filter_upwards [axis.continuous.continuousAt.eventually (isOpen_Ioo.eventually_mem i)] with u hu
  have j : c ∈ Ico (c-1/2) (c-1/2+1) := by constructor <;> linarith
  change ((axis u : Circle) = (c:Circle)) ↔ axis u - c = 0
  rw [sub_eq_zero]
  exact (AddCircle.injOn_coe_Ico 1 (c-1/2)).eq_iff ⟨hu.1.le,hu.2⟩ j

theorem level_equation (θ : ℝ) (h : axis z = c) :
    Defines (hypersurface ((cover θ).liftChart z) (level c)) ⊤ (cut c) z := by
  let e := (cover θ).liftChart z
  have t : z ∈ e.target := (cover θ).local_homeomorph.self_mem_localInverseAt_target
  have a : ∀ᶠ u in 𝓝 z, u ∈ hypersurface e (level c) ↔ cut c u = 0 := by
    filter_upwards [e.open_target.eventually_mem t,projection_level θ h] with u hu hv
    change (u ∈ e.target ∧ e.symm u ∈ level c) ↔ _
    rw [and_iff_right hu,show ⇑e.symm = ⇑(πθ θ) from (cover θ).liftChart_symm _]
    exact hv
  exact ⟨a.self_of_nhds.mpr (sub_eq_zero.mpr h),Eventually.of_forall fun u =>
    (cut_analytic c u).contDiffAt,a,cut_regular _ _⟩

end ANNS.ChapterIII.GrauertTorus

