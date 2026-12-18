module

public import Oka.TopDegreeFibreDimensions
public import Oka.FibreDimensionCodimension
public import Oka.AnalyticSetsUnions
public import Oka.AnalyticSpaceCohomologyVariation

/-! Analytic thresholds with the higher-dimensional fibres adjoined, and local codimension estimates. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open AnalyticDimension FibreDimension RegularSequence

def high (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q r : ℕ) : Set Y :=
  {z | r ≤ Cohomology.dimension f M q z} ∪ jumpOn f (moduleSupport M) (q+1)

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem high_analytic (q r : ℕ) : AnalyticSubset Y.A (high f M q r) := by
  have e : high f M q r =
      {z | r ≤ LocalRank.size Y.T Y.scalars ((image f q).obj M) z} ∪
      jumpOn f (moduleSupport M) (q+1) := by
    ext z
    simp only [high,Set.mem_union,Set.mem_ofPred_eq]
    by_cases t : z ∈ jumpOn f (moduleSupport M) (q+1)
    · simp [t]
    · rw [rank h m ((not_jumpOn f (support_analytic_thickening X.T X.atlas m) z q).mp t)]
  rw [e]
  exact AnalyticSets.union (LocalRank.analytic Y.T Y.scalars _ Y.atlas
    (RingHom.ext Y.reduce_constant) (on_support f h m q) r)
    (FibreDimension.support_analytic h m (q+1))

theorem high_subset {r : ℕ} (s : 0 < r) :
    high f M q r ⊆ jumpOn f (moduleSupport M) q :=
  union_subset (level_subset h m s) (jumpOn_mono _ _ (Nat.le_succ _))

theorem high_codim {r : ℕ} (s : 0 < r) (l : 0 < q)
    (t : GenericallyFinite f (moduleSupport M)) {y : Y} {D : Set Y}
    (i : D ⊆ high f M q r) (hy : y ∈ D) :
    localDim Y.A D y + q + 1 ≤ localDim Y.A (f.base '' moduleSupport M) y := by
  have u := i.trans (high_subset h m s)
  have e := localDim_mono Y.A (p := y) (Eventually.of_forall fun _ v => u v)
  exact (add_le_add_left (add_le_add_left e _) _).trans
    (jump_codim (support_analytic_thickening X.T X.atlas m) h t l (u hy))

theorem flat_levels {r n : ℕ} (s : 0 < r)
    (l : ∀ x, FlatOver f.lift M X.scalars x)
    (t : Bounded X.A (moduleSupport M) (n+q)) :
    AnalyticSubset Y.A {y | r ≤ Cohomology.dimension f M q y} ∧
    Bounded Y.A {y | r ≤ Cohomology.dimension f M q y} n :=
  ⟨Cohomology.jump f M q h m l r, level_bound h m s t⟩
end Oka.Grauert.AnalyticSpace.TopDegree
