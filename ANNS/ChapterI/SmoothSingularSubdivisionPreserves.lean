module

public import ANNS.ChapterI.SmoothSingularOrdinary
public import ANNS.ChapterI.SingularSubdivisionOperators
public import ANNS.ChapterI.SimplicialChainSupport

/-! # Ordinary subdivision and its correction preserve actual smooth chains

Every simplex in the universal affine chains is the smooth affine
precomposition already constructed. Thus both actual ordinary operators
preserve the genuine smooth simplicial subcomplex.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Convexity
open scoped Simplicial Classical

namespace ANNS.SmoothSingular
open SimplexCurrents SimplicialChains SimplicialCochains SubdivisionUniversal

universe u v
variable {E : Type v} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

theorem ordinary_affinePrecompose {n k : ℕ} (σ : Simplex E M n)
    (v : Fin (k+1) → Vertex.{u} n) :
    ordinary (affinePrecompose σ (fun i ↦ fromStandard n (v i).down))=
      (evaluation M (ordinary σ)).app (Opposite.op ⦋k⦌) v := by
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  rw [ordinary_apply,affinePrecompose_apply,evaluation_apply]
  change σ.val (affineSimplex (fun i ↦ fromStandard n (v i).down) (fromStandard k x.down))=
    σ.val (fromStandard n (x.down.iConvexComb (fun i ↦ (v i).down)))
  apply congrArg σ.val
  apply (standardHomeomorph n).injective
  change toStandard n (affineSimplex (fun i ↦ fromStandard n (v i).down) (fromStandard k x.down))=
    toStandard n (fromStandard n (x.down.iConvexComb (fun i ↦ (v i).down)))
  rw [toStandard_affineSimplex,toStandard_fromStandard,toStandard_fromStandard]
  simp only [toStandard_fromStandard]

theorem evaluation_smooth {n : ℕ} (s : (SmallSingular.singular M) _⦋n⦌)
    (hs : s ∈ (subcomplex E M).obj _) (k : ℕ) (x : VertexTuples.Chains (Vertex.{u} n) k) :
    pushforward (evaluation M s) k x ∈ SubcomplexChains.chains (subcomplex E M) k := by
  obtain ⟨σ,rfl⟩ := hs
  apply chains_mem_of_generators (VertexTuples.simplicial (Vertex.{u} n)) k
    ((SubcomplexChains.chains (subcomplex E M) k).comap (pushforward (evaluation M (ordinary σ)) k)) _ x
  intro t
  change pushforward (evaluation M (ordinary σ)) k (generator (VertexTuples.simplicial (Vertex.{u} n)) t) ∈
    SubcomplexChains.chains (subcomplex E M) k
  rw [pushforward_generator]
  apply generator_subcomplex
  exact ⟨affinePrecompose σ (fun i ↦ fromStandard n (t i).down),ordinary_affinePrecompose σ t⟩

theorem subdivision_preserves (n : ℕ) {x : SingularSubdivision.Chains M n}
    (hx : x ∈ SubcomplexChains.chains (subcomplex E M) n) :
    SingularSubdivision.subdivision M n x ∈ SubcomplexChains.chains (subcomplex E M) n := by
  rw [← supported_subcomplex] at hx
  apply map_supported (SmallSingular.singular M) n _ (SubcomplexChains.chains (subcomplex E M) n)
    (SingularSubdivision.subdivision M n) _ hx
  intro s hs
  rw [SingularSubdivision.subdivision_generator]
  exact evaluation_smooth s hs n _

theorem correction_preserves (n : ℕ) {x : SingularSubdivision.Chains M n}
    (hx : x ∈ SubcomplexChains.chains (subcomplex E M) n) :
    SingularSubdivision.correction M n x ∈ SubcomplexChains.chains (subcomplex E M) (n+1) := by
  rw [← supported_subcomplex] at hx
  apply map_supported (SmallSingular.singular M) n _ (SubcomplexChains.chains (subcomplex E M) (n+1))
    (SingularSubdivision.correction M n) _ hx
  intro s hs
  rw [SingularSubdivision.correction_generator]
  exact evaluation_smooth s hs (n+1) _

end ANNS.SmoothSingular
