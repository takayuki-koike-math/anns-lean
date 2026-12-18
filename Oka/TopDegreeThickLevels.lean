module

public import Oka.TopDegreeAugmented
public import Oka.TopDegreeThickQuotient
public import Oka.PrincipalPartsProfile

/-! Analytic upper levels for the dimensions on actual infinitesimal fibres without a flatness assumption. -/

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

open AnalyticDimension FibreDimension PrincipalParts

def thickHigh (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q n r : ℕ) : Set Y :=
  {z | r ≤ thickDimension f M q z n} ∪ jumpOn f (moduleSupport M) (q+1)

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem thick_high (q n r : ℕ) : AnalyticSubset Y.A (thickHigh f M q n r) := by
  have e : thickHigh f M q n r =
      {z | r ≤ absoluteLength ((image f q).obj M) z n} ∪
      jumpOn f (moduleSupport M) (q+1) := by
    ext z
    simp only [thickHigh,Set.mem_union,Set.mem_ofPred_eq]
    by_cases t : z ∈ jumpOn f (moduleSupport M) (q+1)
    · simp [t]
    · rw [thick_length h m ((not_jumpOn f (support_analytic_thickening X.T X.atlas m) z q).mp t)]
  rw [e]
  exact AnalyticSets.union (analytic_absolute (on_support f h m q) n r)
    (FibreDimension.support_analytic h m (q+1))

theorem thick_levels (b : Bound f M q) :
    AnalyticLevels (X := Y) (thickDimension f M q) := by
  have a : thickDimension f M q = absoluteLength ((image f q).obj M) :=
    funext fun y => funext fun n => thick_length h m (b y) n
  rw [a]
  exact analytic_absolute (on_support f h m q)

theorem thick_above (b : Bound f M q) (u : ℕ → ℕ) :
    AnalyticSubset Y.A {z | u ≤ thickDimension f M q z} :=
  (thick_levels h m b).above u

theorem thick_compact (b : Bound f M q) (u : ℕ → ℕ) {K : Set Y} (c : IsCompact K) :
    ∃ (r : ℕ) (V : Opens Y), K ⊆ V ∧
      ∀ z ∈ V, u ≤ thickDimension f M q z ↔ ∀ n ≤ r, u n ≤ thickDimension f M q z n :=
  (thick_levels h m b).compact u c
end Oka.Grauert.AnalyticSpace.TopDegree
