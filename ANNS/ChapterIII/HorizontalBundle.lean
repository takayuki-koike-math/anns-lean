module

public import ANNS.ChapterIII.LeviFlat
public import ANNS.ChapterIII.TangentSpan
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # ANNS III.1, pp.344–345. Local trivializations of the complex tangent planes -/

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

variable {y N : H n}

def proj (ρ : H n → ℝ) (N x : H n) : H n →ₗ[ℂ] H n where
  toFun u := projectAlong ρ N u x
  map_add' u v := by
    simp only [projectAlong,map_add,add_div,add_smul]
    abel
  map_smul' c u := by
    simp only [projectAlong,map_smul,smul_eq_mul,RingHom.id_apply,smul_sub,smul_smul,
      mul_div_assoc]

theorem proj_normal (h : del ρ x N ≠ 0) : proj ρ N x N = 0 := by
  change projectAlong ρ N N x = 0
  rw [projectAlong,div_self h,one_smul,sub_self]

theorem proj_comp (h : del ρ x N ≠ 0) (y v : H n) :
    proj ρ N x (proj ρ N y v) = proj ρ N x v := by
  change proj ρ N x (v - _ • N) = _
  rw [map_sub,map_smul,proj_normal h,smul_zero,sub_zero]

def identify (hx : del ρ x N ≠ 0) (hy : del ρ y N ≠ 0) :
    tangent ρ x ≃L[ℂ] tangent ρ y :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun u := ⟨proj ρ N y u.val,project_mem hy u.val⟩
      invFun u := ⟨proj ρ N x u.val,project_mem hx u.val⟩
      left_inv u := Subtype.ext ((proj_comp hx _ _).trans (project_fixed u.property N))
      right_inv u := Subtype.ext ((proj_comp hy _ _).trans (project_fixed u.property N))
      map_add' u v := Subtype.ext (map_add (proj ρ N y) u.val v.val)
      map_smul' c u := Subtype.ext (map_smul (proj ρ N y) c u.val) }

theorem joint_proj {k : ℕ∞ω} (hρ : ContDiffAt ℝ (k+1) ρ x)
    (hN : del ρ x N ≠ 0) (u : H n) :
    ContDiffAt ℝ k (fun p : H n × H n ↦ proj ρ N p.1 p.2) (x,u) := by
  let L := fderiv ℝ (lift ρ)
  have hd : ContDiffAt ℝ k (fun p : H n × H n ↦ L p.1) (x,u) :=
    ((smooth_lift hρ).fderiv_right (m := k) le_rfl).comp _ contDiffAt_fst
  have hj : ContDiffAt ℝ k (fun p : H n × H n ↦ I • p.2) (x,u) :=
    (Cartesian.rot (H n)).contDiff.contDiffAt.comp _ contDiffAt_snd
  have hv : ContDiffAt ℝ k (fun p : H n × H n ↦ del ρ p.1 p.2) (x,u) :=
    ((hd.clm_apply contDiffAt_snd).sub (contDiffAt_const.mul (hd.clm_apply hj))).div_const _
  have hn : ContDiffAt ℝ k (fun p : H n × H n ↦ del ρ p.1 N) (x,u) :=
    ContDiffAt.comp (g := fun y ↦ del ρ y N) (f := Prod.fst) (x,u) (del_smooth hρ N) contDiffAt_fst
  change ContDiffAt ℝ k (fun p : H n × H n ↦ p.2 - (del ρ p.1 p.2 / del ρ p.1 N) • N) (x,u)
  simp only [div_eq_mul_inv]
  exact contDiffAt_snd.sub ((hv.mul (hn.inv hN)).smul contDiffAt_const)

theorem local_identification {k : ℕ∞} (hr : Defines M (k+1) ρ x) :
    ∃ N, ∃ hx : del ρ x N ≠ 0, ∀ᶠ y in 𝓝 x, ∃ hy : del ρ y N ≠ 0,
      (∀ u : tangent ρ x, (identify hx hy u).val = proj ρ N y u.val) ∧
      (∀ v : tangent ρ y, ((identify hx hy).symm v).val = proj ρ N x v.val) ∧
      ∀ u, ContDiffAt ℝ k (fun p : H n × H n ↦ proj ρ N p.1 p.2) (y,u) := by
  have hs : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (↑k+1) ρ y := hr.regularity
  have hd := hs.self_of_nhds
  obtain ⟨N,hN⟩ : ∃ N, del ρ x N ≠ 0 := by
    by_contra! h
    exact partial_ne_zero (hd.differentiableAt (by simp)) hr.regular (LinearMap.ext h)
  refine ⟨N,hN,?_⟩
  filter_upwards [hs,(del_smooth hd N).continuousAt.eventually_ne hN] with y hy hn
  exact ⟨hn,fun _ ↦ rfl,fun _ ↦ rfl,joint_proj hy hn⟩

theorem horizontal_rank (hr : Defines M 2 ρ x) : Module.finrank ℝ (tangent ρ x) + 2 = 2*n := by
  have hs : ContDiffAt ℝ 2 ρ x := Filter.Eventually.self_of_nhds hr.regularity
  have he := tangent_dim (hs.differentiableAt (by norm_num)) hr.regular
  rw [← Module.finrank_mul_finrank ℝ ℂ (tangent ρ x),Complex.finrank_real_complex]
  omega

end ANNS.ChapterIII.Hypersurface
