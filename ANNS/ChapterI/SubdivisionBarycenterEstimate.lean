module

public import ANNS.ChapterI.SubdivisionAffineSimplex
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.Convex

/-! # The quantitative barycenter estimate for subdivision

For an n-simplex of diameter at most D, its barycenter is at distance
at most n/(n+1) times D from every point of its convex hull. This is
the strict shrinkage estimate needed after adjoining the barycenter.
-/

@[expose] public section
noncomputable section
open scoped BigOperators

namespace ANNS.SubdivisionGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def average (n : ℕ) (v : Fin (n+1) → E) : E :=
  ((n+1 : ℝ)⁻¹) • ∑ i,v i

def ratio (n : ℕ) : ℝ := n/(n+1)

theorem ratio_nonneg (n : ℕ) : 0 ≤ ratio n := by unfold ratio; positivity

theorem ratio_lt_one (n : ℕ) : ratio n < 1 := by
  unfold ratio
  apply (div_lt_one (by positivity)).mpr
  linarith

theorem ratio_mono (n : ℕ) : ratio n ≤ ratio (n+1) := by
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

theorem average_mem (n : ℕ) (v : Fin (n+1) → E) {S : Set E}
    (hS : Convex ℝ S) (hv : ∀ i,v i ∈ S) : average n v ∈ S := by
  unfold average
  rw [Finset.smul_sum]
  apply hS.sum_mem (fun _ _ ↦ by positivity) _ (fun i _ ↦ hv i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity)

theorem average_mem_convexHull (n : ℕ) (v : Fin (n+1) → E) :
    average n v ∈ convexHull ℝ (Set.range v) :=
  average_mem n v (convex_convexHull ℝ _) (fun i ↦ subset_convexHull ℝ _ ⟨i,rfl⟩)

theorem average_sub (n : ℕ) (v : Fin (n+1) → E) (x : E) :
    average n v-x=((n+1 : ℝ)⁻¹) • ∑ i,(v i-x) := by
  rw [Finset.sum_sub_distrib,smul_sub,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  simp only [Nat.cast_add,Nat.cast_one,inv_mul_cancel₀ (by positivity : (n+1 : ℝ) ≠ 0),one_smul]
  rfl

theorem average_dist_vertex (n : ℕ) (v : Fin (n+1) → E) (D : ℝ)
    (hv : ∀ i j,dist (v i) (v j) ≤ D) (i : Fin (n+1)) :
    dist (average n v) (v i) ≤ ratio n*D := by
  have hsum : ∑ j : Fin (n+1),‖v j-v i‖ ≤ (n : ℝ)*D := by
    have hi : i ∈ (Finset.univ : Finset (Fin (n+1))) := Finset.mem_univ _
    rw [← Finset.sum_erase_add _ _ hi]
    simp only [sub_self,norm_zero,add_zero]
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i,D := Finset.sum_le_sum (fun j _ ↦ by
        simpa only [dist_eq_norm] using hv j i)
      _ = (n : ℝ)*D := by simp [Finset.card_erase_of_mem hi,nsmul_eq_mul]
  rw [dist_eq_norm,average_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (n+1 : ℝ)⁻¹ * ∑ j : Fin (n+1),‖v j-v i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (n+1 : ℝ)⁻¹ * ((n : ℝ)*D) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ratio n*D := by unfold ratio; ring

theorem average_dist_convexHull (n : ℕ) (v : Fin (n+1) → E) (D : ℝ)
    (hv : ∀ i j,dist (v i) (v j) ≤ D) {x : E} (hx : x ∈ convexHull ℝ (Set.range v)) :
    dist (average n v) x ≤ ratio n*D := by
  have h : convexHull ℝ (Set.range v) ⊆ Metric.closedBall (average n v) (ratio n*D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨i,rfl⟩
    change dist (v i) (average n v) ≤ ratio n*D
    rw [dist_comm]
    exact average_dist_vertex n v D hv i
  simpa only [Metric.mem_closedBall,dist_comm] using h hx

end ANNS.SubdivisionGeometry
