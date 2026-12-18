module

public import Oka.TopDegreeThickLocal
public import Oka.TopDegreeThickness
public import Oka.PrincipalPartsFree

/-! Uniform detection of local freeness of a higher direct image by one sufficiently high actual infinitesimal fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 140000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open AnalyticDimension PrincipalParts LocalRank
variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem one_order (q : ℕ) {K : Set Y} (c : IsCompact K) :
    ∃ (k : ℕ) (V : Opens Y), K ⊆ V ∧ ∀ z ∈ V, ∀ n ≥ k,
      Bounded X.A (moduleSupport M ∩ Fiber f.base z) q →
      (FreeNear ((image f q).obj M) z (Cohomology.dimension f M q z) ↔
        thickDimension f M q z n =
          Cohomology.dimension f M q z * ringLength Y.T Y.scalars z (n+1)) := by
  obtain ⟨k,V,i,t⟩ := compact_free (on_support f h m q) c
  refine ⟨k,V,i,fun z hz n l b => ?_⟩
  rw [thick_length h m b,rank h m b]
  exact t z hz n l

theorem one_order_flat (q : ℕ) {K : Set Y} (c : IsCompact K) :
    ∃ (k : ℕ) (V : Opens Y), K ⊆ V ∧ ∀ z ∈ V, ∀ n ≥ k,
      Bounded X.A (moduleSupport M ∩ Fiber f.base z) q →
      (LocalRank.FlatAt Y.T Y.scalars ((image f q).obj M) z ↔
        thickDimension f M q z n =
          Cohomology.dimension f M q z * ringLength Y.T Y.scalars z (n+1)) := by
  obtain ⟨k,V,i,t⟩ := one_order h m q c
  refine ⟨k,V,i,fun z hz n l b => ?_⟩
  rw [← t z hz n l b,rank h m b]
  exact flat_size Y.T Y.scalars _ z Y.atlas (RingHom.ext Y.reduce_constant) (on_support f h m q)
end Oka.Grauert.AnalyticSpace.TopDegree
