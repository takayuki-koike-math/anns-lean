module

public import ANNS.ChapterIII.LeviPair
public import ANNS.ChapterIII.WirtingerProducts

/-! # ANNS V.4.6. Wirtinger and Levi product identities -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open Filter Set Wirtinger Levi
open scoped Topology ContDiff ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} {s χ : E → ℝ} {t ε : ℝ}

theorem dx (h : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ f x :=
  h.differentiableAt (by norm_num)

theorem c2_near (h : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := h.eventually (by simp)

theorem d_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (u : E) :
    D (fun y => f y + g y) x u = D f x u + D g x u := by
  simp only [D,fderiv_fun_add hf hg,add_apply]
  ring

theorem db_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (u : E) :
    Db (fun y => f y + g y) x u = Db f x u + Db g x u := by
  simp only [Db,fderiv_fun_add hf hg,add_apply]
  ring

theorem db_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (u : E) :
    Db (fun y => f y * g y) x u = Db f x u * g x + f x * Db g x u := by
  simp only [Db,fderiv_fun_mul hf hg,add_apply,
    smul_apply,smul_eq_mul]
  ring

theorem db_diff (hf : ContDiffAt ℝ 2 f x) (u : E) :
    DifferentiableAt ℝ (fun z => Db f z u) x :=
  (smooth_Db hf u).differentiableAt one_ne_zero

theorem levi_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (u v : E) :
    levi (fun y => f y + g y) x u v = levi f x u v + levi g x u v := by
  unfold levi
  have e : (fun y => Db (fun w => f w + g w) y v) =ᶠ[𝓝 x] fun y => Db f y v + Db g y v :=
    ((c2_near hf).and (c2_near hg)).mono fun _ h => db_add (dx h.1) (dx h.2) v
  exact (D_congr e u).trans (d_add (db_diff hf v) (db_diff hg v) u)

theorem levi_mul (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (u v : E) :
    levi (fun y => f y * g y) x u v =
      levi f x u v * g x + Db f x v * D g x u + (D f x u * Db g x v + f x * levi g x u v) := by
  have e : (fun y => Db (fun w => f w * g w) y v) =ᶠ[𝓝 x]
      fun y => Db f y v * g y + f y * Db g y v :=
    ((c2_near hf).and (c2_near hg)).mono fun _ h => db_mul (dx h.1) (dx h.2) v
  have p := db_diff hf v
  have q := db_diff hg v
  unfold levi
  exact (D_congr e u).trans ((d_add (p.mul (dx hg)) ((dx hf).mul q) u).trans
    (congrArg₂ (· + ·) (D_mul p (dx hg) u) (D_mul (dx hf) q u)))

theorem levi_const (c : ℂ) (x u v : E) : levi (fun _ => c) x u v = 0 :=
  levi_zero_Db (Eventually.of_forall fun _ => Db_holomorphic (differentiableAt_const c) v) u

theorem d_const (c : ℂ) (x u : E) : D (fun _ => c) x u = 0 := by
  simp [D]

theorem db_const (c : ℂ) (x u : E) : Db (fun _ => c) x u = 0 :=
  Db_holomorphic (differentiableAt_const c) u

theorem levi_scale (c : ℂ) (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    levi (fun y => c * f y) x u v = c * levi f x u v := by
  rw [levi_mul (f := fun _ => c) contDiffAt_const hf,levi_const,db_const,d_const]
  ring

end ANNS.ChapterIII.UedaLevi
