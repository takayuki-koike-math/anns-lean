module

public import ANNS.ChapterIII.CupBarycentricDet

/-! # Coordinates and signs of the cones in the barycentric subdivision -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
namespace GeometricIteration
open SubdivisionUniversal
open Matrix
open scoped Matrix
variable {p : ℕ}

def apex (p : ℕ) : Vertex.{0} p := center p p (vertices p)
def cone (i : Fin (p+2)) (v : Tuple p) : Tuple (p+1) :=
  Fin.cons (apex (p+1)) (SubdivisionUniversal.face p i ∘ v)

def mass (p : ℕ) : ℝ := ((p:ℝ)+1)⁻¹

theorem mass_pos (p : ℕ) : 0 < mass p := by unfold mass; positivity

theorem apex_coord (i : Fin (p+1)) : (apex p).down.weights i = mass p := by
  have h := congrFun (center_coordinates.{0} p p (vertices p)) i
  change (apex p).down.weights i = _ at h
  rw [h]
  simp [mass,SubdivisionGeometry.average,coordinates,vertices,Finset.sum_apply,
    Convexity.StdSimplex.weights_single,Finsupp.single_apply]

theorem face_coord (i : Fin (p+2)) (v : Vertex.{0} p) :
    coordinates (p+1) (SubdivisionUniversal.face p i v) =
      i.insertNth (α:=fun _ => ℝ) 0 (coordinates p v) := by
  have hw {n : ℕ} (w : Vertex.{0} n) :
      coordinates n w = barycentric n (fromStandard n w.down).val := by
    funext j
    rw [← toStandard_weights,toStandard_fromStandard]
    rfl
  rw [hw,hw]
  change barycentric (p+1) (fromStandard (p+1) (v.down.map i.succAbove)).val = _
  rw [fromStandard_face]
  exact barycentric_face _ _ _

theorem cone_zero (i k : Fin (p+2)) (v : Tuple p) :
    full (cone i v) k 0 = mass (p+1) := by
  simp only [full,of_apply,cone,Fin.cons_zero,apex_coord]

theorem cone_missing (i : Fin (p+2)) (v : Tuple p) (j : Fin (p+1)) :
    full (cone i v) i j.succ = 0 := by
  change coordinates (p+1) (SubdivisionUniversal.face p i (v j)) i = 0
  rw [face_coord,Fin.insertNth_apply_same]

theorem cone_old (i : Fin (p+2)) (v : Tuple p) (k j : Fin (p+1)) :
    full (cone i v) (i.succAbove k) j.succ = full v k j := by
  change coordinates (p+1) (SubdivisionUniversal.face p i (v j)) (i.succAbove k) = _
  rw [face_coord,Fin.insertNth_apply_succAbove]
  rfl

theorem param_weights (v : Tuple p) {x : ModelSpace p} (hx : x ∈ simplex p)
    (k : Fin (p+1)) :
    barycentric p (param v x) k = ∑ j,barycentric p x j * full v k j := by
  let w := fun j => fromStandard p (v j).down
  change barycentric p (affineMap w x) k = _
  rw [affineMap_standard w (show simplex p from ⟨x,hx⟩),← toStandard_weights,
    toStandard_fromStandard,SubdivisionAffine.combination_weights]
  simp only [w,toStandard_fromStandard]
  rfl

theorem param_inj (v : Tuple p) (hd : (full v).det ≠ 0) : Function.Injective (param v) := by
  have hi : IsUnit (delta v) := by
    rwa [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,← full_det]
  intro x y h
  rw [param_linear] at h
  exact Matrix.mulVec_injective_of_isUnit hi (add_left_cancel h)

theorem cone_det (i : Fin (p+2)) (v : Tuple p) :
    (full (cone i v)).det = (-1:ℝ)^i.val * mass (p+1) * (full v).det := by
  have h : (full (cone i v)).submatrix i.succAbove Fin.succ = full v := by
    ext k j
    exact cone_old i v k j
  rw [Matrix.det_succ_row _ i,Fin.sum_univ_succ]
  simp [cone_zero,cone_missing,h]

theorem cone_sign (i : Fin (p+2)) (L : Tiling p) (j : L.J) :
    0 < (((-1:ℤ)^i.val * L.w j : ℤ) : ℝ) * (full (cone i (L.v j))).det := by
  obtain ⟨y,hy⟩ := simplex_inside p
  have h := L.orient j y hy
  rw [param_det] at h
  rw [cone_det,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  have he : (-1:ℝ)^i.val * (-1:ℝ)^i.val = 1 := by rw [← mul_pow,neg_one_mul,neg_neg,one_pow]
  convert mul_pos (mass_pos (p+1)) h using 1
  calc
    _ = ((-1:ℝ)^i.val * (-1:ℝ)^i.val) * (mass (p+1) * ((L.w j:ℝ) * (full (L.v j)).det)) := by ring
    _ = _ := by rw [he,one_mul]

end GeometricIteration
end ANNS.ChapterIII.IntersectionCup
