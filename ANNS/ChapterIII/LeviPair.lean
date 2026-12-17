module

public import ANNS.ChapterIII.LeviConjugate

/-! # ANNS III.1.11. Sesquilinearity of the Levi pairing in arbitrary directions -/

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

theorem Db_add (f : E → ℂ) (x u v : E) : Db f x (u+v) = Db f x u + Db f x v := by
  simp only [Db,smul_add,map_add]
  ring

theorem Db_smul (f : E → ℂ) (x u : E) (c : ℂ) : Db f x (c • u) = conj c * Db f x u := by
  have hi (v : E) : Db f x (I • v) = -I * Db f x v := by
    simp only [Db,smul_smul,I_mul_I,neg_one_smul,map_neg]
    apply Complex.ext <;> simp <;> ring
  have hreal (v : E) (r : ℝ) : Db f x (r • v) = (r:ℂ) * Db f x v := by
    simp only [Db,smul_comm I r,map_smul,real_smul]
    ring
  conv_lhs => rw [← re_add_im c,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul,
    Db_add,hreal,hreal,hi]
  conv_rhs => rw [← re_add_im c,map_add,map_mul,conj_I,conj_ofReal,conj_ofReal]
  ring

theorem levi_add_left (f : E → ℂ) (x u v w : E) :
    levi f x (u+v) w = levi f x u w + levi f x v w := D_add _ _ _ _

theorem levi_left (f : E → ℂ) (x u v : E) (c : ℂ) :
    levi f x (c • u) v = c * levi f x u v := D_smul _ _ _ _

theorem levi_add_right (hf : ContDiffAt ℝ 2 f x) (u v w : E) :
    levi f x u (v+w) = levi f x u v + levi f x u w := by
  rw [← mixed hf,← mixed hf,← mixed hf,Db_add]

theorem levi_right (hf : ContDiffAt ℝ 2 f x) (u v : E) (c : ℂ) :
    levi f x u (c • v) = conj c * levi f x u v := by
  rw [← mixed hf,← mixed hf,Db_smul]

def complexDifferential (f : E → ℂ) (x : E) : E →ₗ[ℂ] ℂ where
  toFun := D f x
  map_add' := D_add f x
  map_smul' c v := D_smul f x v c

def conjugateDifferential (f : E → ℂ) (x : E) : E →ₗ⋆[ℂ] ℂ where
  toFun := Db f x
  map_add' := Db_add f x
  map_smul' c v := Db_smul f x v c

def leviMap (f : E → ℂ) (x : E) (hf : ContDiffAt ℝ 2 f x) : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ where
  toFun u := {
    toFun := levi f x u
    map_add' := levi_add_right hf u
    map_smul' := fun c v ↦ levi_right hf u v c }
  map_add' u v := LinearMap.ext fun w ↦ levi_add_left f x u v w
  map_smul' c u := LinearMap.ext fun v ↦ levi_left f x u v c

theorem levi_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : E →L[ℂ] F) {g : F → ℂ} (hg : ContDiffAt ℝ 2 g (L x)) (u v : E) :
    levi (g ∘ L) x u v = levi g (L x) (L u) (L v) := by
  have he : (fun y ↦ Db (g ∘ L) y v) =ᶠ[𝓝 x] (fun z ↦ Db g z (L v)) ∘ L := by
    filter_upwards [L.continuous.continuousAt.eventually (hg.eventually (by simp))] with y hy
    have hd := (hy.differentiableAt (by norm_num)).hasFDerivAt
    rw [Db,(hd.comp y (L.hasFDerivAt.restrictScalars ℝ)).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',map_smul,
      Function.comp_apply,Db]
  rw [levi,D_congr he,D_chain ((smooth_Db hg (L v)).differentiableAt (by simp))
    L.differentiableAt, L.fderiv]
  rfl

end ANNS.ChapterIII.Levi
