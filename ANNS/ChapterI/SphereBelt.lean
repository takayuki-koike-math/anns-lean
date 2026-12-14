module

public import ANNS.ChapterI.SphereLatitude

/-! # ANNS I.7.17(iii): the overlap is homotopy equivalent to the equator

We prove the stronger product homeomorphism with the open latitude interval.
Shrinking this contractible interval gives the equatorial homotopy equivalence.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology Metric ContinuousMap
open scoped InnerProductSpace

namespace ANNS.Spheres

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v : E}

theorem interval_height_sq_lt_one {a : ℝ} (ha : a < 1) (t : Ioo (-a) a) : t.val^2 < 1 := by
  have ht := t.property
  have hb : -1 < t.val ∧ t.val < 1 := by constructor <;> linarith [ht.1,ht.2]
  nlinarith [sq_nonneg (t.val+1),sq_nonneg (t.val-1)]

def latitudePoint (hv : ‖v‖ = 1) {a : ℝ} (ha : a < 1)
    (u : sphere (0 : (ℝ ∙ v)ᗮ) 1) (t : Ioo (-a) a) : belt v a :=
  ⟨⟨latitudeVector v u t.val,
      mem_sphere_zero_iff_norm.mpr (latitudeVector_norm hv u (interval_height_sq_lt_one ha t).le)⟩,
    (mem_belt_iff v a _).mpr (by rw [latitudeVector_height hv]; exact t.property)⟩

theorem beltHeight_latitudePoint (hv : ‖v‖ = 1) {a : ℝ} (ha : a < 1)
    (u : sphere (0 : (ℝ ∙ v)ᗮ) 1) (t : Ioo (-a) a) :
    beltHeight (latitudePoint hv ha u t) = t :=
  Subtype.ext (latitudeVector_height hv u t.val)

theorem beltDirection_latitudePoint (hv : ‖v‖ = 1) {a : ℝ} (ha : a < 1)
    (u : sphere (0 : (ℝ ∙ v)ᗮ) 1) (t : Ioo (-a) a) :
    beltDirection hv ha (latitudePoint hv ha u t) = u := by
  have hs : 0 < Real.sqrt (1-t.val^2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr (interval_height_sq_lt_one ha t))
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  apply Subtype.ext
  change ‖(ℝ ∙ v)ᗮ.orthogonalProjectionOnto (latitudeVector v u t.val)‖⁻¹ •
      (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (latitudeVector v u t.val) = u.val
  rw [latitudeVector_projection, norm_smul, Real.norm_eq_abs, abs_of_pos hs, hu,
    mul_one, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

theorem continuous_beltHeight (v : E) (a : ℝ) : Continuous (beltHeight (v := v) (a := a)) := by
  unfold beltHeight
  fun_prop

theorem continuous_beltDirection (hv : ‖v‖ = 1) {a : ℝ} (ha : a < 1) :
    Continuous (beltDirection hv ha) := by
  have hc : Continuous (fun x : belt v a ↦ (ℝ ∙ v)ᗮ.orthogonalProjectionOnto x.val.val) :=
    (ℝ ∙ v)ᗮ.orthogonalProjectionOnto.continuous.comp
      (continuous_subtypeVal.comp continuous_subtypeVal)
  apply Continuous.subtype_mk
  exact (hc.norm.inv₀ (fun x ↦ (belt_projection_norm_pos hv ha x).ne')).smul hc

theorem continuous_latitudePoint (hv : ‖v‖ = 1) {a : ℝ} (ha : a < 1) :
    Continuous (fun p : sphere (0 : (ℝ ∙ v)ᗮ) 1 × Ioo (-a) a ↦ latitudePoint hv ha p.1 p.2) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  unfold latitudeVector
  fun_prop

/-- The spherical belt is a product, with no compactness or dimensional assumptions. -/
def beltHomeomorph (hv : ‖v‖ = 1) {a : ℝ} (ha : a < 1) :
    belt v a ≃ₜ sphere (0 : (ℝ ∙ v)ᗮ) 1 × Ioo (-a) a where
  toFun x := (beltDirection hv ha x,beltHeight x)
  invFun p := latitudePoint hv ha p.1 p.2
  left_inv x := Subtype.ext (Subtype.ext (latitudeVector_direction_height hv ha x))
  right_inv p := Prod.ext (beltDirection_latitudePoint hv ha p.1 p.2)
    (beltHeight_latitudePoint hv ha p.1 p.2)
  continuous_toFun := (continuous_beltDirection hv ha).prodMk (continuous_beltHeight v a)
  continuous_invFun := continuous_latitudePoint hv ha

/-- I.7.17(iii): contract the open latitude interval to obtain the equator. -/
def beltHomotopyEquiv (hv : ‖v‖ = 1) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    belt v a ≃ₕ sphere (0 : (ℝ ∙ v)ᗮ) 1 := by
  have : ContractibleSpace (Ioo (-a) a) :=
    (convex_Ioo (-a) a).contractibleSpace ⟨0, by constructor <;> linarith⟩
  exact (beltHomeomorph hv ha').toHomotopyEquiv.trans
    (((HomotopyEquiv.refl _).prodCongr (ContractibleSpace.hequiv_unit (Ioo (-a) a)).some).trans
      (Homeomorph.prodUnique _ Unit).toHomotopyEquiv)

def mini_exercise_7_17_iii (hv : ‖v‖ = 1) :
    ↥(cap v (1/100) ∩ cap (-v) (1/100)) ≃ₕ sphere (0 : (ℝ ∙ v)ᗮ) 1 :=
  beltHomotopyEquiv hv (by norm_num) (by norm_num)

end ANNS.Spheres
