module

public import ANNS.ChapterI.SubdivisionMesh

/-! # Iterated actual subdivision has geometrically decreasing mesh -/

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

def meshSupport (n : ℕ) (D : ℝ) : Submodule ℤ (Chains V n) :=
  supported (simplicial V) n (fun s ↦ ∀ i j,dist (coord (s i)) (coord (s j)) ≤ D)

include hc in
theorem subdivision_mesh (n : ℕ) (D : ℝ) {x : Chains V n} (hx : x ∈ meshSupport coord n D) :
    subdivision V center n x ∈ meshSupport coord n (ratio n*D) := by
  apply map_supported (simplicial V) n _ (meshSupport coord n (ratio n*D))
    (subdivision V center n) _ hx
  intro s hs
  exact (supported_mono (simplicial V) n (fun _ ht ↦ ht.2))
    (subdivision_refined coord center hc n s D hs)

include hc in
theorem subdivision_pow_mesh (n N : ℕ) (D : ℝ) {x : Chains V n} (hx : x ∈ meshSupport coord n D) :
    ((subdivision V center n)^N) x ∈ meshSupport coord n ((ratio n)^N*D) := by
  induction N with
  | zero => simpa only [pow_zero,one_apply_eq_self,one_mul] using hx
  | succ N ih =>
    rw [pow_succ' (subdivision V center n) N,mul_apply_eq_comp]
    have h := subdivision_mesh coord center hc n ((ratio n)^N*D) ih
    simpa only [pow_succ',mul_assoc] using h

theorem convexHull_dist_le (n : ℕ) (s : Fin (n+1) → E) (D : ℝ)
    (hs : ∀ i j,dist (s i) (s j) ≤ D) {x y : E}
    (hx : x ∈ convexHull ℝ (Set.range s)) (hy : y ∈ convexHull ℝ (Set.range s)) : dist x y ≤ D := by
  have h1 (j : Fin (n+1)) : convexHull ℝ (Set.range s) ⊆ Metric.closedBall (s j) D := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨i,rfl⟩
    exact hs i j
  have h2 : convexHull ℝ (Set.range s) ⊆ Metric.closedBall x D := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨i,rfl⟩
    change dist (s i) x ≤ D
    rw [dist_comm]
    exact h1 i hx
  rw [dist_comm]
  exact h2 hy

include hc in
theorem subdivision_convexSupport {S : Set E} (hS : Convex ℝ S) (n : ℕ)
    {x : Chains V n} (hx : x ∈ vertexSupport V (coord ⁻¹' S) n) :
    subdivision V center n x ∈ vertexSupport V (coord ⁻¹' S) n := by
  apply subdivision_vertexSupport V (coord ⁻¹' S) center _ n hx
  intro k s hs
  change coord (center k s) ∈ S
  rw [hc]
  exact average_mem k (coord ∘ s) hS hs

include hc in
theorem correction_convexSupport {S : Set E} (hS : Convex ℝ S) (n : ℕ)
    {x : Chains V n} (hx : x ∈ vertexSupport V (coord ⁻¹' S) n) :
    correction V center n x ∈ vertexSupport V (coord ⁻¹' S) (n+1) := by
  apply correction_vertexSupport V (coord ⁻¹' S) center _ n hx
  intro k s hs
  change coord (center k s) ∈ S
  rw [hc]
  exact average_mem k (coord ∘ s) hS hs

end ANNS.SubdivisionGeometry
