module

public import ANNS.ChapterIII.HorizontalBracket

/-! # ANNS III.1.16(iv). Smooth local sections with arbitrary prescribed tangent value -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining

variable {n : ℕ} {ρ σ a : H n → ℝ} {M : Set (H n)} {x : H n}

open Cartesian VectorField

variable {U V U' V' : H n → H n}

variable {k : ℕ∞} {u N : H n}

theorem del_smooth {j : ℕ∞ω} (hρ : ContDiffAt ℝ (j+1) ρ x) (v : H n) :
    ContDiffAt ℝ j (fun y ↦ del ρ y v) x := by
  have hd := (smooth_lift hρ).fderiv_right (m := j) le_rfl
  exact ((hd.clm_apply (contDiffAt_const (c := v))).sub
    (contDiffAt_const.mul (hd.clm_apply (contDiffAt_const (c := I • v))))).div_const _

def projectAlong (ρ : H n → ℝ) (N u y : H n) :=
  u - (del ρ y u / del ρ y N) • N

theorem project_smooth {j : ℕ∞ω} (hρ : ContDiffAt ℝ (j+1) ρ x)
    (hN : del ρ x N ≠ 0) (u : H n) :
    ContDiffAt ℝ j (projectAlong ρ N u) x := by
  change ContDiffAt ℝ j (fun y ↦ u - (del ρ y u / del ρ y N) • N) x
  simp only [div_eq_mul_inv]
  exact contDiffAt_const.sub (((del_smooth hρ u).mul ((del_smooth hρ N).inv hN)).smul contDiffAt_const)

theorem project_mem (hN : del ρ x N ≠ 0) (u : H n) :
    projectAlong ρ N u x ∈ tangent ρ x := by
  rw [tangent,LinearMap.mem_ker,projectAlong,map_sub,map_smul,smul_eq_mul,
    div_mul_cancel₀ _ hN,sub_self]

theorem project_fixed (hu : u ∈ tangent ρ x) (N : H n) : projectAlong ρ N u x = u := by
  rw [projectAlong,show del ρ x u = 0 from hu,zero_div,zero_smul,sub_zero]

theorem horizontal_extension (hr : Defines M (k+1) ρ x) (hu : u ∈ tangent ρ x) :
    ∃ V : H n → H n, Near k V x ∧ V x = u ∧ ∀ᶠ y in 𝓝 x, V y ∈ tangent ρ y := by
  have hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (↑k+1) ρ y := hr.regularity
  have hd := hs.self_of_nhds
  obtain ⟨N,hN⟩ : ∃ N, del ρ x N ≠ 0 := by
    by_contra! h
    exact partial_ne_zero (hd.differentiableAt (by simp)) hr.regular (LinearMap.ext h)
  have hn := (del_smooth hd N).continuousAt.eventually_ne hN
  refine ⟨projectAlong ρ N u,?_,project_fixed hu N,hn.mono fun _ h ↦ project_mem h u⟩
  filter_upwards [hn,hs] with _ h h' using project_smooth h' h u

theorem smooth_section (hr : Defines M ⊤ ρ x) (hu : u ∈ tangent ρ x) :
    ∃ V : H n → H n, Near ⊤ V x ∧ V x = u ∧ Horizontal M ρ x V := by
  obtain ⟨V,hv,he,h⟩ := horizontal_extension (k := ⊤) (M := M) (by simpa) hu
  exact ⟨V,hv,he,h.mono fun _ h _ ↦ h⟩

end ANNS.ChapterIII.Hypersurface
