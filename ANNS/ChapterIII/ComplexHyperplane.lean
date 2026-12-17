module

public import ANNS.ChapterIII.Hessian
public import ANNS.ChapterIII.DefiningSign

/-! # ANNS III.1.12. Intrinsic tangent equations (100)–(102) -/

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

def lift (ρ : H n → ℝ) (z : H n) : ℂ := ρ z

theorem smooth_lift {k : ℕ∞ω} (hr : ContDiffAt ℝ k ρ x) : ContDiffAt ℝ k (lift ρ) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x hr

theorem lift_real (ρ : H n → ℝ) (y : H n) : conj (lift ρ y) = lift ρ y := conj_ofReal _

theorem lift_diff (hr : DifferentiableAt ℝ ρ x) :
    fderiv ℝ (lift ρ) x = Complex.ofRealCLM.comp (fderiv ℝ ρ x) :=
  (Complex.ofRealCLM.hasFDerivAt.comp x hr.hasFDerivAt).fderiv

def del (ρ : H n → ℝ) (x : H n) := complexDifferential (lift ρ) x

def tangent (ρ : H n → ℝ) (x : H n) := LinearMap.ker (del ρ x)

theorem partial_eq (hr : DifferentiableAt ℝ ρ x) (v : H n) :
    del ρ x v = ((fderiv ℝ ρ x v : ℂ) - I * fderiv ℝ ρ x (I • v)) / 2 := by
  change D (lift ρ) x v = _
  rw [D,lift_diff hr]
  rfl

theorem tangent_iff (ρ : H n → ℝ) (x v : H n) :
    v ∈ tangent ρ x ↔ D (lift ρ) x v = 0 := Iff.rfl

theorem formula_102 (hr : DifferentiableAt ℝ ρ x) (v : H n) :
    v ∈ tangent ρ x ↔ fderiv ℝ ρ x v = 0 ∧ fderiv ℝ ρ x (I • v) = 0 := by
  rw [tangent,LinearMap.mem_ker,partial_eq hr,div_eq_zero_iff,or_iff_left (by norm_num : (2:ℂ) ≠ 0)]
  simp [Complex.ext_iff]

theorem partial_ne_zero (hr : DifferentiableAt ℝ ρ x) (hd : fderiv ℝ ρ x ≠ 0) :
    del ρ x ≠ 0 := by
  intro h
  apply hd
  exact ContinuousLinearMap.ext fun v ↦ ((formula_102 hr v).mp
    (show del ρ x v = 0 by rw [h];rfl)).1

theorem tangent_dim (hr : DifferentiableAt ℝ ρ x) (hd : fderiv ℝ ρ x ≠ 0) :
    Module.finrank ℂ (tangent ρ x) + 1 = n := by
  have h := LinearMap.finrank_range_add_finrank_ker (del ρ x)
  have he : LinearMap.range (del ρ x) = ⊤ :=
    LinearMap.range_eq_top.mpr (by
      obtain ⟨v,hv⟩ : ∃ v, del ρ x v ≠ 0 := by
        by_contra! h'
        exact partial_ne_zero hr hd (LinearMap.ext h')
      intro c
      exact ⟨(c/del ρ x v) • v, by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]⟩)
  rw [he,finrank_top,Module.finrank_self,Module.finrank_pi,Fintype.card_fin,add_comm] at h
  exact h

theorem db_zero (hr : DifferentiableAt ℝ ρ x) {v : H n} (hv : v ∈ tangent ρ x) :
    Db (lift ρ) x v = 0 := by
  obtain ⟨h₁,h₂⟩ := (formula_102 hr _).mp hv
  simp [Db,lift_diff hr,h₁,h₂]

def form (ρ : H n → ℝ) (x u v : H n) := levi (lift ρ) x u v

theorem formula_101 (hr : ContDiffAt ℝ 2 ρ x) (u v : tangent ρ x) :
    form ρ x u v = ∑ i, ∑ j, hessian (lift ρ) x i j * u.val i * conj (v.val j) := by
  rw [form,levi_matrix (smooth_lift hr),h_matrix]
  simp only [mulVec,dotProduct,Pi.star_apply,star_def,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end ANNS.ChapterIII.Hypersurface
