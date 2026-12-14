module

public import ANNS.ChapterI.SphereBelt

/-! # The literal Euclidean cover from ANNS I.7.17

This specializes the coordinate-free cap and belt results to x_n > -1/100
and x_n < 1/100 in the Euclidean sphere. The equator has exactly n real
coordinates, so its sphere is the S^(n-1) appearing in part (iii).
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology Metric ContinuousMap
open scoped InnerProductSpace

namespace ANNS.Spheres

def north (n : ℕ) : EuclideanSpace ℝ (Fin (n+1)) :=
  EuclideanSpace.basisFun (Fin (n+1)) ℝ (Fin.last n)

theorem norm_north (n : ℕ) : ‖north n‖ = 1 :=
  (EuclideanSpace.basisFun (Fin (n+1)) ℝ).orthonormal.norm_eq_one _

theorem inner_north (n : ℕ) (x : EuclideanSpace ℝ (Fin (n+1))) :
    ⟪north n,x⟫_ℝ = x (Fin.last n) := by
  simp only [north, EuclideanSpace.basisFun_inner]

def upperCap (n : ℕ) : Set (sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :=
  cap (-north n) (1/100)

def lowerCap (n : ℕ) : Set (sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :=
  cap (north n) (1/100)

theorem mem_upperCap (n : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :
    x ∈ upperCap n ↔ -(1/100 : ℝ) < x.val (Fin.last n) := by
  change ⟪-north n,x.val⟫_ℝ < (1/100 : ℝ) ↔ _
  rw [inner_neg_left,inner_north]
  constructor <;> intro h <;> linarith

theorem mem_lowerCap (n : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :
    x ∈ lowerCap n ↔ x.val (Fin.last n) < (1/100 : ℝ) := by
  change ⟪north n,x.val⟫_ℝ < (1/100 : ℝ) ↔ _
  rw [inner_north]

theorem euclidean_open_cover (n : ℕ) :
    IsOpen (upperCap n) ∧ IsOpen (lowerCap n) ∧ upperCap n ∪ lowerCap n = univ := by
  refine ⟨isOpen_cap _ _,isOpen_cap _ _,?_⟩
  rw [union_comm]
  exact caps_cover (north n) (by norm_num)

theorem euclidean_caps_contractible (n : ℕ) :
    ContractibleSpace (upperCap n) ∧ ContractibleSpace (lowerCap n) :=
  ⟨(mini_exercise_7_17_ii (norm_north n)).2,(mini_exercise_7_17_ii (norm_north n)).1⟩

def equatorCoordinates (n : ℕ) :
    (ℝ ∙ north n)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton n
    (ne_zero_of_norm_ne_zero (by rw [norm_north]; norm_num))).repr

def equatorHomeomorph (n : ℕ) :
    sphere (0 : (ℝ ∙ north n)ᗮ) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  (equatorCoordinates n).toHomeomorph.subtype (fun x ↦ by
    simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.coe_toHomeomorph,
      LinearIsometryEquiv.norm_map])

/-- The original U_n ∩ V_n is homotopy equivalent to the (n-1)-sphere. -/
def euclidean_beltHomotopyEquiv (n : ℕ) :
    ↥(upperCap n ∩ lowerCap n) ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  (Homeomorph.setCongr (inter_comm (upperCap n) (lowerCap n))).toHomotopyEquiv.trans
    ((mini_exercise_7_17_iii (norm_north n)).trans (equatorHomeomorph n).toHomotopyEquiv)

end ANNS.Spheres
