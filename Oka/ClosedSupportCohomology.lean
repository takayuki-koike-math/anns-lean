module

public import Oka.ClosedSupportUnit
public import Oka.FiniteComparisonCohomology

/-! Cohomology of a sheaf supported on a closed subspace, naturally identified with cohomology on the subspace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedSupport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {F G : AbSheaf X} {f : TopCat.of X ⟶ TopCat.of Y}
variable {L N : AbSheaf Y} {U V W : Opens Y} {D P Q : Opens X}
variable (h : Topology.IsClosedEmbedding f)


variable [T2Space X]

/-- Excision to a closed subspace using mathlib's actual pullback of abelian sheaves. -/
def cohomology (h : Topology.IsClosedEmbedding f) (hs : Supported f L) (q : ℕ) :
    L.H q ≃+ ((inverseImage f).obj L).H q :=
  (isoH (recovery h hs) q).trans
    (FiniteComparison.cohomology (finite h) _ q).symm

theorem compare (hs : Supported f L) (q : ℕ) (x : L.H q) :
    FiniteComparison.cohomology (finite h) _ q (cohomology h hs q x) =
      Sheaf.H.map (recovery h hs).hom q x :=
  AddEquiv.apply_symm_apply _ _

theorem natural (hs : Supported f L) (ht : Supported f N) (a : L ⟶ N) (q : ℕ) (x : L.H q) :
    cohomology h ht q (Sheaf.H.map a q x) =
      Sheaf.H.map ((inverseImage f).map a) q (cohomology h hs q x) := by
  apply (FiniteComparison.cohomology (finite h) ((inverseImage f).obj N) q).injective
  rw [compare,FiniteComparison.natural,compare,← Sheaf.H.map_comp_apply,
    ← Sheaf.H.map_comp_apply,recovery_natural h hs ht a]

end Oka.Grauert.ClosedSupport
