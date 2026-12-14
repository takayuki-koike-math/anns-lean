module

public import ANNS.ChapterI.SphereCaps

/-! # Latitude and equatorial direction in the overlap of spherical caps -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology Metric
open scoped InnerProductSpace

namespace ANNS.Spheres

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v : E}

def belt (v : E) (a : ℝ) : Set (sphere (0 : E) 1) := cap v a ∩ cap (-v) a

theorem mem_belt_iff (v : E) (a : ℝ) (x : sphere (0 : E) 1) :
    x ∈ belt v a ↔ -a < ⟪v,x.val⟫_ℝ ∧ ⟪v,x.val⟫_ℝ < a := by
  change (_ < a ∧ ⟪-v,x.val⟫_ℝ < a) ↔ _
  rw [inner_neg_left]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem unit_split (hv : ‖v‖ = 1) (x : E) :
    x = ⟪v,x⟫_ℝ • v + ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto x : E) := by
  calc
    x = (ℝ ∙ v).starProjection x + (ℝ ∙ v)ᗮ.starProjection x :=
      ((ℝ ∙ v).starProjection_add_starProjection_orthogonal x).symm
    _ = _ := by rw [Submodule.starProjection_unit_singleton ℝ hv x]; rfl

theorem norm_projection_sq (hv : ‖v‖ = 1) (x : sphere (0 : E) 1) :
    ‖(ℝ ∙ v)ᗮ.orthogonalProjectionOnto x.val‖^2 = 1 - ⟪v,x.val⟫_ℝ^2 := by
  let y := (ℝ ∙ v)ᗮ.orthogonalProjectionOnto x.val
  have hy : ⟪v,y.val⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ)
    (⟪v,x.val⟫_ℝ • v) y.val (by simp [inner_smul_left,hy])
  rw [← unit_split hv x.val] at hp
  have hx : ‖x.val‖ = 1 := by simpa only [mem_sphere_zero_iff_norm] using x.property
  simp only [← sq, hx, norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs, one_pow] at hp
  change ‖y.val‖^2 = _
  linarith

theorem belt_height_sq_lt_one {a : ℝ} (ha : a < 1) (x : belt v a) :
    ⟪v,x.val.val⟫_ℝ^2 < 1 := by
  have hx := (mem_belt_iff v a x.val).mp x.property
  have hh : -1 < ⟪v,x.val.val⟫_ℝ ∧ ⟪v,x.val.val⟫_ℝ < 1 := by constructor <;> linarith [hx.1,hx.2]
  nlinarith [sq_nonneg (⟪v,x.val.val⟫_ℝ + 1), sq_nonneg (⟪v,x.val.val⟫_ℝ - 1)]

theorem belt_projection_norm_pos (hv : ‖v‖ = 1) {a : ℝ} (ha : a < 1) (x : belt v a) :
    0 < ‖(ℝ ∙ v)ᗮ.orthogonalProjectionOnto x.val.val‖ := by
  have hp := norm_projection_sq hv x.val
  have hh := belt_height_sq_lt_one ha x
  nlinarith [norm_nonneg ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto x.val.val)]

def beltHeight {a : ℝ} (x : belt v a) : Ioo (-a) a :=
  ⟨⟪v,x.val.val⟫_ℝ,(mem_belt_iff v a x.val).mp x.property⟩

def beltDirection (hv : ‖v‖ = 1) {a : ℝ} (ha : a < 1) (x : belt v a) :
    sphere (0 : (ℝ ∙ v)ᗮ) 1 :=
  ⟨‖(ℝ ∙ v)ᗮ.orthogonalProjectionOnto x.val.val‖⁻¹ •
    (ℝ ∙ v)ᗮ.orthogonalProjectionOnto x.val.val, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (ne_of_gt (belt_projection_norm_pos hv ha x))]⟩

def latitudeVector (v : E) (u : sphere (0 : (ℝ ∙ v)ᗮ) 1) (t : ℝ) : E :=
  Real.sqrt (1-t^2) • u.val.val + t • v

theorem latitudeVector_height (hv : ‖v‖ = 1)
    (u : sphere (0 : (ℝ ∙ v)ᗮ) 1) (t : ℝ) : ⟪v,latitudeVector v u t⟫_ℝ = t := by
  have hu : ⟪v,u.val.val⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.val.property
  simp [latitudeVector, inner_add_right, inner_smul_right, hu,hv]

theorem latitudeVector_norm (hv : ‖v‖ = 1)
    (u : sphere (0 : (ℝ ∙ v)ᗮ) 1) {t : ℝ} (ht : t^2 ≤ 1) : ‖latitudeVector v u t‖ = 1 := by
  have hu : ‖u.val.val‖ = 1 := by
    change ‖u.val‖ = 1
    exact mem_sphere_zero_iff_norm.mp u.property
  have ho : ⟪u.val.val,v⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.val.property
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ)
    (Real.sqrt (1-t^2) • u.val.val) (t • v) (by simp [inner_smul_left,inner_smul_right,ho])
  simp only [← sq,norm_smul,Real.norm_eq_abs,hu,hv,mul_one,sq_abs,
    Real.sq_sqrt (sub_nonneg.mpr ht)] at hp
  change ‖latitudeVector v u t‖ ^ 2 = _ at hp
  nlinarith [norm_nonneg (latitudeVector v u t)]

theorem latitudeVector_projection (v : E) (u : sphere (0 : (ℝ ∙ v)ᗮ) 1) (t : ℝ) :
    (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (latitudeVector v u t) = Real.sqrt (1-t^2) • u.val := by
  simp [latitudeVector, map_add, map_smul,
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]

theorem latitudeVector_direction_height (hv : ‖v‖ = 1) {a : ℝ} (ha : a < 1) (x : belt v a) :
    latitudeVector v (beltDirection hv ha x) (beltHeight x).val = x.val.val := by
  have hp := norm_projection_sq hv x.val
  have he : Real.sqrt (1 - ⟪v,x.val.val⟫_ℝ^2) =
      ‖(ℝ ∙ v)ᗮ.orthogonalProjectionOnto x.val.val‖ := by
    rw [← hp, Real.sqrt_sq_eq_abs, abs_norm]
  change Real.sqrt (1 - ⟪v,x.val.val⟫_ℝ^2) •
    (‖(ℝ ∙ v)ᗮ.orthogonalProjectionOnto x.val.val‖⁻¹ •
      ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto x.val.val : E)) + ⟪v,x.val.val⟫_ℝ • v = _
  rw [he, smul_smul, mul_inv_cancel₀ (ne_of_gt (belt_projection_norm_pos hv ha x)), one_smul]
  rw [add_comm]
  exact (unit_split hv x.val.val).symm

end ANNS.Spheres
