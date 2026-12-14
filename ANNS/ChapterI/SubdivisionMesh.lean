module

public import ANNS.ChapterI.SubdivisionVertexSupport
public import ANNS.ChapterI.SubdivisionBarycenterEstimate

/-! # Mesh shrinkage of the actual recursive subdivision chain

Every simplex occurring in the subdivided chain stays in the original
convex hull and has diameter at most n/(n+1) times the original bound.
The assertion uses the actual span of generators, so cancellations and
integer coefficients cause no support ambiguity.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial BigOperators Classical

namespace ANNS.SubdivisionGeometry

open SimplicialChains VertexTuples
universe u v
variable {V : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coord : V → E) (center : ∀ n : ℕ,(Fin (n+1) → V) → V)
    (hc : ∀ n s,coord (center n s)=average n (coord ∘ s))

def refined {n : ℕ} (s : Fin (n+1) → V) (D : ℝ) (t : Fin (n+1) → V) : Prop :=
  (∀ i,coord (t i) ∈ convexHull ℝ (Set.range (coord ∘ s))) ∧
    ∀ i j,dist (coord (t i)) (coord (t j)) ≤ ratio n*D

include hc in
theorem subdivision_refined (n : ℕ) (s : Fin (n+1) → V) (D : ℝ)
    (hs : ∀ i j,dist (coord (s i)) (coord (s j)) ≤ D) :
    subdivision V center n (generator (simplicial V) s) ∈
      supported (simplicial V) n (refined coord s D) := by
  induction n with
  | zero =>
    rw [subdivision_zero]
    apply generator_supported
    constructor
    · intro i
      exact subset_convexHull ℝ _ ⟨i,rfl⟩
    · intro i j
      have hij : i=j := Subsingleton.elim (α := Fin 1) _ _
      subst j
      simp [ratio]
  | succ n ih =>
    have hD : 0 ≤ D := (dist_nonneg (x := coord (s 0)) (y := coord (s 0))).trans (hs 0 0)
    rw [subdivision_generator]
    change cone V (center (n+1) s) n (subdivision V center n
      (((SimplicialCochains.integerComplex (simplicial V)).d (n+1) n).hom
        (generator (simplicial V) s))) ∈ _
    rw [boundary_generator,map_sum,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_zsmul,map_zsmul]
    apply (supported (simplicial V) (n+1) (refined coord s D)).toAddSubgroup.zsmul_mem
    let face : Fin (n+1) → V := s ∘ i.succAbove
    have hface : ∀ j k,dist (coord (face j)) (coord (face k)) ≤ D :=
      fun j k ↦ hs (i.succAbove j) (i.succAbove k)
    have hhull : convexHull ℝ (Set.range (coord ∘ face)) ⊆ convexHull ℝ (Set.range (coord ∘ s)) := by
      apply convexHull_mono
      rintro _ ⟨j,rfl⟩
      exact ⟨i.succAbove j,rfl⟩
    have hcenter : coord (center (n+1) s) ∈ convexHull ℝ (Set.range (coord ∘ s)) := by
      rw [hc]
      exact average_mem_convexHull (n+1) (coord ∘ s)
    have havg {z : E} (hz : z ∈ convexHull ℝ (Set.range (coord ∘ s))) :
        dist (coord (center (n+1) s)) z ≤ ratio (n+1)*D := by
      rw [hc]
      exact average_dist_convexHull (n+1) (coord ∘ s) D hs hz
    apply map_supported (simplicial V) n (refined coord face D)
      (supported (simplicial V) (n+1) (refined coord s D)) (cone V (center (n+1) s) n) _
      (ih face hface)
    intro t ht
    rw [cone_generator]
    apply generator_supported
    constructor
    · intro j
      exact Fin.cases hcenter (fun k ↦ hhull (ht.1 k)) j
    · intro j k
      refine Fin.cases ?_ (fun a ↦ ?_) j
      · refine Fin.cases ?_ (fun b ↦ ?_) k
        · change dist (coord (center (n+1) s)) (coord (center (n+1) s)) ≤ _
          rw [dist_self]
          exact mul_nonneg (ratio_nonneg _) hD
        · exact havg (hhull (ht.1 b))
      · refine Fin.cases ?_ (fun b ↦ ?_) k
        · change dist (coord (t a)) (coord (center (n+1) s)) ≤ _
          rw [dist_comm]
          exact havg (hhull (ht.1 a))
        · exact (ht.2 a b).trans (mul_le_mul_of_nonneg_right (ratio_mono n) hD)

end ANNS.SubdivisionGeometry
