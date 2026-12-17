module

public import ANNS.ChapterIII.SecondWirtinger

/-! # ANNS III.1.11–12. Levi pairing, conjugation and commutation of mixed partials -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Levi

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : E → ℂ} {x : E}

theorem Db_congr (h : f =ᶠ[𝓝 x] g) (v : E) : Db f x v = Db g x v := by
  rw [Db,Db,h.fderiv_eq]

theorem levi_congr (h : f =ᶠ[𝓝 x] g) (u v : E) : levi f x u v = levi g x u v :=
  D_congr (h.eventuallyEq_nhds.mono fun _ hy ↦ Db_congr hy v) u

theorem fderiv_D (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fun y ↦ D f y v) x u = (second f x u v - I * second f x u (I • v)) / 2 := by
  have hd (w : E) := (contDiff_direction hf w).differentiableAt (by simp)
  have h := ((hd v).hasFDerivAt.sub
    ((hd (I • v)).hasFDerivAt.const_mul I)).mul_const (2:ℂ)⁻¹
  have h' := h.fderiv
  simp only [Pi.sub_apply,← div_eq_mul_inv] at h'
  unfold D
  rw [h']
  simp only [smul_apply,sub_apply,smul_eq_mul,second_eval hf]
  ring

theorem mixed (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    Db (fun z ↦ D f z u) x v = levi f x u v := by
  rw [levi_formula hf,Db,fderiv_D hf,fderiv_D hf,second_symm hf v u,
    second_symm hf v (I • u),second_symm hf (I • v) u,second_symm hf (I • v) (I • u)]
  linear_combination -(second f x (I • u) (I • v)) / 4 * I_sq

theorem levi_conj (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    levi (fun z ↦ conj (f z)) x u v = conj (levi f x v u) := by
  have he : (fun z ↦ Db (fun y ↦ conj (f y)) z v) =ᶠ[𝓝 x] fun z ↦ conj (D f z v) := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact Db_conj (hy.differentiableAt (by norm_num)) v
  rw [levi,D_congr he,D_conj ((smooth_D hf v).differentiableAt (by simp)),mixed hf]

theorem levi_real (hf : ContDiffAt ℝ 2 f x) (hr : ∀ᶠ z in 𝓝 x, conj (f z) = f z) (u v : E) :
    levi f x u v = conj (levi f x v u) :=
  (levi_congr (f := fun z ↦ conj (f z)) hr u v).symm.trans (levi_conj hf u v)

theorem levi_zero_Db {v : E} (h : ∀ᶠ z in 𝓝 x, Db f z v = 0) (u : E) : levi f x u v = 0 := by
  rw [levi,D_congr (g := fun _ ↦ 0) h]
  simp [D]

theorem levi_zero_D {u : E} (hf : ContDiffAt ℝ 2 f x) (h : ∀ᶠ z in 𝓝 x, D f z u = 0) (v : E) :
    levi f x u v = 0 := by
  rw [← mixed hf,Db_congr (g := fun _ ↦ 0) h]
  simp [Db]

end ANNS.ChapterIII.Levi
