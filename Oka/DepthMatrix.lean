module

public import Oka.DepthSandwich

/-! Reading the projectivity ideal as the annihilator of a single explicit class of matrices. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Depth
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 198000
open RingTheory Sequence IsLocalRing
open scoped ENat
variable {R : Type} [CommRing R]
variable {M N V L : Type} [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable [AddCommGroup V] [Module R V]
variable [AddCommGroup L] [Module R L]
variable {p q : Ideal R} {n k d : ℕ} {x : R} {l : List R}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem projective_matrix (T : J → I → R) {g : (I → R) →ₗ[R] L}
    (a : g.ker = Submodule.span R (Set.range T)) (v : Function.Surjective g) (s : R) :
    s ∈ projectiveIdeal R L ↔ s • vector T ∈ Submodule.span R (Set.range (columns T)) := by
  have r : Function.Exact (Fintype.linearCombination R T) g := by
    rw [LinearMap.exact_iff,Fintype.range_linearCombination,a]
  rw [presentation r v,matrix_iff,entries_linear]

theorem free_matrix [IsLocalRing R] [Module.Finite R L] (T : J → I → R)
    {g : (I → R) →ₗ[R] L} (a : g.ker = Submodule.span R (Set.range T))
    (v : Function.Surjective g) :
    Module.Free R L ↔ vector T ∈ Submodule.span R (Set.range (columns T)) := by
  rw [← free_iff,Ideal.eq_top_iff_one,projective_matrix T a v,one_smul]

omit [Fintype I] [Fintype J] in
theorem map_columns {S : Type} [CommRing S] (φ : R →+* S) (T : J → I → R) (p : I × J) :
    (fun z => φ (columns T p z)) = columns (fun j i => φ (T j i)) p := by
  funext
  exact map_mul _ _ _
end Oka.Grauert.Depth
