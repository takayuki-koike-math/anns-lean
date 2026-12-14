module

public import ANNS.ChapterI.SubdivisionVertexHomotopy
public import ANNS.ChapterI.SimplicialChainSupport

/-! # Subdivision and correction preserve geometric vertex support

The condition on a center is local: if every vertex lies in a set, its
chosen center lies there as well. Convex sets with barycentric centers
will satisfy this without a topological or homological input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial BigOperators Classical

namespace ANNS.VertexTuples

open SimplicialChains SimplicialCochains
universe u
variable (V : Type u) (S : Set V)

def vertexSupport (n : ℕ) : Submodule ℤ (Chains V n) :=
  supported (simplicial V) n (fun s ↦ ∀ i,s i ∈ S)

theorem generator_vertexSupport {n : ℕ} (s : Fin (n+1) → V) (hs : ∀ i,s i ∈ S) :
    generator (simplicial V) s ∈ vertexSupport V S n :=
  generator_supported (simplicial V) n _ hs

theorem boundary_vertexSupport (n : ℕ) {x : Chains V (n+1)} (hx : x ∈ vertexSupport V S (n+1)) :
    boundary V n x ∈ vertexSupport V S n := by
  apply map_supported (simplicial V) (n+1) _ (vertexSupport V S n) (boundary V n) _ hx
  intro s hs
  change ((integerComplex (simplicial V)).d (n+1) n).hom (generator (simplicial V) s) ∈ _
  rw [boundary_generator]
  apply Submodule.sum_mem
  intro i _
  apply (vertexSupport V S n).toAddSubgroup.zsmul_mem
  exact generator_vertexSupport V S (s ∘ i.succAbove) (fun j ↦ hs (i.succAbove j))

theorem cone_vertexSupport (v : V) (hv : v ∈ S) (n : ℕ) {x : Chains V n}
    (hx : x ∈ vertexSupport V S n) : cone V v n x ∈ vertexSupport V S (n+1) := by
  apply map_supported (simplicial V) n _ (vertexSupport V S (n+1)) (cone V v n) _ hx
  intro s hs
  rw [cone_generator]
  apply generator_vertexSupport V S
  intro i
  exact Fin.cases hv hs i

variable (center : ∀ n : ℕ,(Fin (n+1) → V) → V)
    (hc : ∀ n s,(∀ i,s i ∈ S) → center n s ∈ S)

include hc in
theorem subdivision_vertexSupport (n : ℕ) {x : Chains V n} (hx : x ∈ vertexSupport V S n) :
    subdivision V center n x ∈ vertexSupport V S n := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    apply map_supported (simplicial V) (n+1) _ (vertexSupport V S (n+1)) (subdivision V center (n+1)) _ hx
    intro s hs
    rw [subdivision_generator]
    exact cone_vertexSupport V S (center (n+1) s) (hc (n+1) s hs) n
      (ih (boundary_vertexSupport V S n (generator_vertexSupport V S s hs)))

include hc in
theorem correction_vertexSupport (n : ℕ) {x : Chains V n} (hx : x ∈ vertexSupport V S n) :
    correction V center n x ∈ vertexSupport V S (n+1) := by
  induction n with
  | zero => exact (vertexSupport V S 1).zero_mem
  | succ n ih =>
    apply map_supported (simplicial V) (n+1) _ (vertexSupport V S (n+2)) (correction V center (n+1)) _ hx
    intro s hs
    rw [correction_generator]
    apply cone_vertexSupport V S (center (n+1) s) (hc (n+1) s hs) (n+1)
    have hg := generator_vertexSupport V S s hs
    exact (vertexSupport V S (n+1)).sub_mem
      ((vertexSupport V S (n+1)).sub_mem hg (subdivision_vertexSupport V S center hc (n+1) hg))
      (ih (boundary_vertexSupport V S n hg))

end ANNS.VertexTuples
