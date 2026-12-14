module

public import ANNS.ChapterI.CubeStandardCoordinates
public import ANNS.ChapterI.LocalDiffeomorphismForms

/-! # Every nonempty coordinate rectangle is smoothly equivalent to the cube

The maps are the explicit coordinatewise affine rescalings. The empty
coordinate type, and hence dimension zero, is included.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace
open scoped ContDiff

namespace ANNS.OpenRectangle
variable {n : ℕ} (a b : Fin n → ℝ)

def domain : Opens (Fin n → ℝ) :=
  ⟨{x | ∀ i,a i<x i ∧ x i<b i},by
    have h := isOpen_iInter_of_finite (fun i : Fin n ↦
      (isOpen_lt (continuous_const : Continuous (fun _ : Fin n → ℝ ↦ a i)) (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) (continuous_const : Continuous (fun _ : Fin n → ℝ ↦ b i))))
    convert h using 1
    ext x
    simp⟩

def rescale (x : Fin n → ℝ) (i : Fin n) : ℝ := (x i-a i)/(b i-a i)
def unscale (x : Fin n → ℝ) (i : Fin n) : ℝ := a i+(b i-a i)*x i

theorem rescale_smooth : ContDiff ℝ ∞ (rescale a b) := by
  apply contDiff_pi.mpr
  intro i
  exact ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).sub contDiff_const).div_const _

theorem unscale_smooth : ContDiff ℝ ∞ (unscale a b) := by
  apply contDiff_pi.mpr
  intro i
  exact contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i))

variable (h : ∀ i,a i<b i)

include h in
theorem rescale_mem {x : Fin n → ℝ} (hx : x ∈ domain a b) :
    rescale a b x ∈ CompactCube.standardDomain n := by
  intro i
  have hi : 0<b i-a i := sub_pos.mpr (h i)
  constructor
  · exact div_pos (sub_pos.mpr (hx i).1) hi
  · exact (div_lt_one hi).mpr (sub_lt_sub_right (hx i).2 (a i))

include h in
theorem unscale_mem {x : Fin n → ℝ} (hx : x ∈ CompactCube.standardDomain n) :
    unscale a b x ∈ domain a b := by
  intro i
  have hi := h i
  have hx0 := (hx i).1
  have hx1 := (hx i).2
  change a i<a i+(b i-a i)*x i ∧ a i+(b i-a i)*x i<b i
  constructor <;> nlinarith

include h in
theorem unscale_rescale (x : Fin n → ℝ) : unscale a b (rescale a b x)=x := by
  funext i
  dsimp [unscale,rescale]
  field_simp [ne_of_gt (sub_pos.mpr (h i))]
  ring

include h in
theorem rescale_unscale (x : Fin n → ℝ) : rescale a b (unscale a b x)=x := by
  funext i
  dsimp [unscale,rescale]
  field_simp [ne_of_gt (sub_pos.mpr (h i))]
  ring

def cube : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ) where
  toFun := rescale a b
  invFun := unscale a b
  source := domain a b
  target := CompactCube.standardDomain n
  map_source' _ hx := rescale_mem a b h hx
  map_target' _ hx := unscale_mem a b h hx
  left_inv' x _ := unscale_rescale a b h x
  right_inv' x _ := rescale_unscale a b h x
  continuousOn_toFun := (rescale_smooth a b).continuous.continuousOn
  continuousOn_invFun := (unscale_smooth a b).continuous.continuousOn
  open_source := (domain a b).isOpen
  open_target := (CompactCube.standardDomain n).isOpen

theorem cube_smooth : ContDiffOn ℝ ∞ (cube a b h) (cube a b h).source :=
  (rescale_smooth a b).contDiffOn

theorem cube_symm_smooth : ContDiffOn ℝ ∞ (cube a b h).symm (cube a b h).target :=
  (unscale_smooth a b).contDiffOn

theorem cube_source : LocalDiffeomorphism.source (cube a b h)=domain a b := rfl
theorem cube_target : LocalDiffeomorphism.target (cube a b h)=CompactCube.standardDomain n := rfl

end ANNS.OpenRectangle
