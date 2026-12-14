module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Tactic

/-! # Spherical caps in ANNS I.7.17(ii)

The Appendix uses stereographic projection. We compute its image exactly:
the cap with height < a is an open ball of radius sqrt(4(1+a)/(1-a)).
This proves contractibility for the literal threshold 1/100, as well as
every threshold strictly between -1 and 1.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology Metric
open scoped InnerProductSpace

namespace ANNS.Spheres

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v : E}

def cap (v : E) (a : ℝ) : Set (sphere (0 : E) 1) := {x | ⟪v,x.val⟫_ℝ < a}

theorem isOpen_cap (v : E) (a : ℝ) : IsOpen (cap v a) :=
  isOpen_lt (continuous_const.inner continuous_subtypeVal) continuous_const

def capRadius (a : ℝ) : ℝ := Real.sqrt (4*(1+a)/(1-a))

theorem capRadius_pos {a : ℝ} (ha : -1 < a) (ha' : a < 1) : 0 < capRadius a := by
  unfold capRadius
  apply Real.sqrt_pos.mpr
  exact div_pos (by linarith) (by linarith)

theorem capRadius_sq {a : ℝ} (ha : -1 < a) (ha' : a < 1) :
    (1-a) * capRadius a ^ 2 = 4*(1+a) := by
  have hd : 0 < 1-a := by linarith
  rw [capRadius, Real.sq_sqrt (le_of_lt (div_pos (by linarith) hd))]
  field_simp

theorem inner_stereoInvFun (hv : ‖v‖ = 1) (w : (ℝ ∙ v)ᗮ) :
    ⟪v,(stereoInvFun hv w).val⟫_ℝ = (‖w‖^2+4)⁻¹ * (‖w‖^2-4) := by
  have hw : ⟪v,w.val⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  simp [stereoInvFun_apply, inner_add_right, inner_smul_right, hw, hv]

theorem stereoInvFun_mem_cap_iff (hv : ‖v‖ = 1) {a : ℝ}
    (ha : -1 < a) (ha' : a < 1) (w : (ℝ ∙ v)ᗮ) :
    stereoInvFun hv w ∈ cap v a ↔ w ∈ ball 0 (capRadius a) := by
  change ⟪v,(stereoInvFun hv w).val⟫_ℝ < a ↔ _
  rw [inner_stereoInvFun, mem_ball_zero_iff]
  have hd : 0 < ‖w‖^2 + 4 := by positivity
  have ha0 : 0 < 1-a := by linarith
  have hR := capRadius_pos ha ha'
  have hRsq := capRadius_sq ha ha'
  rw [inv_mul_lt_iff₀' hd]
  have he : (‖w‖^2-4 < a*(‖w‖^2+4)) ↔
      ((1-a)*‖w‖^2 < (1-a)*capRadius a^2) := by
    rw [hRsq]
    constructor <;> intro h <;> nlinarith
  rw [he, mul_lt_mul_iff_right₀ ha0]
  constructor <;> intro h <;> nlinarith [norm_nonneg w]

theorem cap_ne_pole (hv : ‖v‖ = 1) {a : ℝ} (ha : a < 1)
    (x : cap v a) : x.val.val ≠ v := by
  intro he
  have hx := x.property
  change ⟪v,x.val.val⟫_ℝ < a at hx
  rw [he, real_inner_self_eq_norm_sq, hv] at hx
  norm_num at hx
  linarith

/-- The literal stereographic homeomorphism from the cap onto an open ball. -/
def capHomeomorph (hv : ‖v‖ = 1) {a : ℝ} (ha : -1 < a) (ha' : a < 1) :
    cap v a ≃ₜ ball (0 : (ℝ ∙ v)ᗮ) (capRadius a) where
  toFun x := ⟨stereoToFun v x.val.val, by
    apply (stereoInvFun_mem_cap_iff hv ha ha' _).mp
    rw [stereo_left_inv hv (cap_ne_pole hv ha' x)]
    exact x.property⟩
  invFun w := ⟨stereoInvFun hv w.val, (stereoInvFun_mem_cap_iff hv ha ha' w.val).mpr w.property⟩
  left_inv x := Subtype.ext (stereo_left_inv hv (cap_ne_pole hv ha' x))
  right_inv w := Subtype.ext (stereo_right_inv hv w.val)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuousOn_stereoToFun.comp_continuous
      (continuous_subtypeVal.comp continuous_subtypeVal)
    intro x
    change ⟪v,x.val.val⟫_ℝ ≠ 1
    have hx : ⟪v,x.val.val⟫_ℝ < a := x.property
    linarith
  continuous_invFun :=
    ((continuous_stereoInvFun hv).comp continuous_subtypeVal).subtype_mk _

theorem cap_contractible (hv : ‖v‖ = 1) {a : ℝ} (ha : -1 < a) (ha' : a < 1) :
    ContractibleSpace (cap v a) := by
  have : ContractibleSpace (ball (0 : (ℝ ∙ v)ᗮ) (capRadius a)) :=
    (convex_ball _ _).contractibleSpace (nonempty_ball.mpr (capRadius_pos ha ha'))
  exact (capHomeomorph hv ha ha').contractibleSpace

theorem caps_cover (v : E) {a : ℝ} (ha : 0 < a) : cap v a ∪ cap (-v) a = univ := by
  apply eq_univ_of_forall
  intro x
  change ⟪v,x.val⟫_ℝ < a ∨ ⟪-v,x.val⟫_ℝ < a
  rw [inner_neg_left]
  by_cases h : ⟪v,x.val⟫_ℝ < a
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- I.7.17(ii), including the precise overlap width used in ANNS. -/
theorem mini_exercise_7_17_ii (hv : ‖v‖ = 1) :
    ContractibleSpace (cap v (1/100)) ∧ ContractibleSpace (cap (-v) (1/100)) :=
  ⟨cap_contractible hv (by norm_num) (by norm_num),
   cap_contractible (by simpa using hv) (by norm_num) (by norm_num)⟩

end ANNS.Spheres
