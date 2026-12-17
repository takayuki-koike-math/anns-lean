module

public import ANNS.ChapterIII.HolomorphicJacobian
public import ANNS.ChapterIII.JetCorrection
public import ANNS.ChapterIII.Hessian

/-! # ANNS III.1, p.374. Naturality of the Levi form for nonlinear holomorphic maps -/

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

variable {n m k : ℕ} {F : H n → H m} {G : H m → H k} {g : H m → ℂ} {x : H n}

theorem Db_chain (hg : DifferentiableAt ℝ g (F x)) (hF : DifferentiableAt ℂ F x)
    (v : H n) : Db (g ∘ F) x v = Db g (F x) (fderiv ℂ F x v) := by
  rw [Db,(hg.hasFDerivAt.comp x (hF.hasFDerivAt.restrictScalars ℝ)).fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_restrictScalars',map_smul,Db]

theorem Db_expand (g : H m → ℂ) (y w : H m) :
    Db g y w = ∑ i, Db g y (e i) * conj (w i) := by
  change conjugateDifferential g y w = _
  conv_lhs => rw [← NormalCoordinates.coordinates_sum w,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (Db_smul g y (e i) (w i)).trans (mul_comm _ _)

theorem levi_expand (hg : ContDiffAt ℝ 2 g (F x)) (u v : H m) :
    levi g (F x) u v = ∑ i, levi g (F x) u (e i) * conj (v i) := by
  change leviMap g (F x) hg u v = _
  conv_lhs => rw [← NormalCoordinates.coordinates_sum v,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (levi_right hg u (e i) (v i)).trans (mul_comm _ _)

theorem D_times_bar {f g : H n → ℂ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℂ g x) (u : H n) :
    D (fun y ↦ f y * conj (g y)) x u = D f x u * conj (g x) := by
  rw [D_mul hf (smooth_conj (hg.restrictScalars ℝ)),D_conj (hg.restrictScalars ℝ),
    Db_holomorphic hg,map_zero,mul_zero,add_zero]

theorem levi_comp (hg : ContDiffAt ℝ 2 g (F x)) (hF : AnalyticAt ℂ F x) (u v : H n) :
    levi (g ∘ F) x u v = levi g (F x) (fderiv ℂ F x u) (fderiv ℂ F x v) := by
  let p (i : Fin m) := (fun y ↦ Db g y (e i)) ∘ F
  let q (i : Fin m) := fun z ↦ fderiv ℂ F z v i
  have hp (i) : DifferentiableAt ℝ (p i) x :=
    ((smooth_Db hg (e i)).differentiableAt (by simp)).comp x
      (hF.differentiableAt.restrictScalars ℝ)
  have hq (i) : DifferentiableAt ℂ (q i) x :=
    differentiableAt_pi.mp (((ContinuousLinearMap.apply ℂ (H m) v).differentiableAt).comp x
      hF.fderiv.differentiableAt) i
  have he : (fun y ↦ Db (g ∘ F) y v) =ᶠ[𝓝 x] (fun z ↦ ∑ i, p i z * conj (q i z)) := by
    filter_upwards [hF.eventually_analyticAt,hF.continuousAt.eventually (hg.eventually (by simp))]
      with y hy hh
    rw [Db_chain (hh.differentiableAt (by norm_num)) hy.differentiableAt,Db_expand]
    rfl
  rw [levi,D_congr he,D_sum (a := fun i z ↦ p i z * conj (q i z))
    (fun i ↦ (hp i).mul (smooth_conj ((hq i).restrictScalars ℝ))),levi_expand hg]
  apply Finset.sum_congr rfl
  intro i _
  rw [D_times_bar (hp i) (hq i)]
  unfold p
  rw [D_chain ((smooth_Db hg (e i)).differentiableAt (by simp)) hF.differentiableAt]
  rfl

theorem formula_127 (hg : ContDiffAt ℝ 2 g (F x)) (hF : AnalyticAt ℂ F x) :
    hessian (g ∘ F) x = pull (hessian g (F x)) (Jacobian.hol F x) := by
  ext i j
  change levi (g ∘ F) x (e i) (e j) = _
  rw [levi_comp hg hF,levi_matrix hg,← h_e (pull (hessian g (F x)) (Jacobian.hol F x)) i j,h_pull,Jacobian.hol_mulVec,
    Jacobian.hol_mulVec]

end ANNS.ChapterIII.Levi
