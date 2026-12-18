module

public import ANNS.ChapterIII.LeviOuterTerm

/-! # ANNS III.2.85. Proposition I.4.7(ii) for finite coordinate tuples with the sup norm, using a single coordinate square as test. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Chain

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic
open scoped ComplexOrder ComplexConjugate Matrix

variable {m n : ℕ} {U V : Set (H n)} {W : Set (H m)} {x y v : H n}
  {f g : H n → ℝ} {u w : H n → WithBot ℝ} {s t r ε : ℝ}

open Strict ANNS

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {F : H n → E} {χ : E → ℝ}

open ANNS.ChapterIII.Gradient.Complexification

variable {G : H n → R m} {q : R m → ℝ} {p : R m} {D₀ : Set (R m)}

theorem quadratic_test {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (L : D →L[ℝ] ℝ) (y w : D) :
    Convexity.hessian (fun z ↦ ‖L z‖ ^ 2) y w w = 2 * ‖L w‖ ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ ‖s‖ ^ 2
  have hd : ContDiff ℝ 2 g := contDiff_norm_sq ℝ
  change sndD (g ∘ L) y w w = _
  rw [sndD_comp hd.contDiffAt L.contDiff.contDiffAt,sndD_linear,map_zero,zero_add,L.fderiv]
  exact Convexity.hessian_norm_sq_apply _ _

theorem strict_tuple (hq : ContDiffAt ℝ 2 q p) :
    Convexity.StrictlyConvexAt q p ↔ Convexity.Positive (Convexity.hessian q p) := by
  refine ⟨?_,Convexity.strictlyConvexAt_of_positive_hessian hq⟩
  intro hs v hv
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let L : R m →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let φ : R m → ℝ := fun w ↦ ‖L w‖ ^ 2
  have hd : ContDiff ℝ 2 φ := (contDiff_norm_sq ℝ).comp L.contDiff
  obtain ⟨V,hv',δ,hδ,h⟩ := hs φ hd.contDiffAt
  obtain ⟨K,hk,hq'⟩ := hq.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨ρ,hρ,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hv' hk)
  have hq'' : ContDiffOn ℝ 2 q (ball p ρ) := hq'.mono (hb.trans inter_subset_right)
  have hc := h.subset (hb.trans inter_subset_left) (convex_ball p ρ)
  have hn := (ChapterI.proposition_4_7_i isOpen_ball (convex_ball p ρ)
    (hq''.sub (contDiffOn_const.mul hd.contDiffOn))).mp hc p (mem_ball_self hρ) v
  rw [Convexity.hessian_sub_smul hq hd.contDiffAt,sub_apply,sub_apply,smul_apply,smul_apply,
    smul_eq_mul] at hn
  have hg : Convexity.hessian φ p v v = 2 * ‖v i‖ ^ 2 := quadratic_test L p v
  rw [hg] at hn
  exact lt_of_lt_of_le (mul_pos hδ (mul_pos (by norm_num)
    (sq_pos_of_pos (norm_pos_iff.mpr hi)))) (sub_nonneg.mp hn)

end ANNS.ChapterIII.Plurisubharmonic.Chain
