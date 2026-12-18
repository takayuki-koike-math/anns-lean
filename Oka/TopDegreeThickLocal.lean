module

public import Oka.TopDegreeThickProfile

/-! All-order tests at the top of the fibre support, requiring a dimension bound only on the fibres being tested. -/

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
variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem thick_actual (q : ℕ) (y : Y)
    (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) q) :
    thickDimension f M q y = absoluteLength ((image f q).obj M) y :=
  funext fun n => thick_length h m b n

theorem thick_upper_at (q : ℕ) (y : Y)
    (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) q) :
    ∀ᶠ z in 𝓝 y, ∀ n, thickDimension f M q z n ≤ thickDimension f M q y n := by
  obtain ⟨U,_,i,_,_,l⟩ := around h m y b
  filter_upwards [U.isOpen.mem_nhds i,(absolute_profile (on_support f h m q)).upper y] with z j t
  rw [thick_actual h m q z (l _ j),thick_actual h m q y b]
  exact t

theorem thick_locus (q : ℕ) (P : (ℕ → ℕ) → Prop) (p : Monotone P) :
    AnalyticSubset Y.A ({y | P (thickDimension f M q y)} ∪ jumpOn f (moduleSupport M) (q+1)) := by
  have e : {y | P (thickDimension f M q y)} ∪ jumpOn f (moduleSupport M) (q+1) =
      {y | P (absoluteLength ((image f q).obj M) y)} ∪ jumpOn f (moduleSupport M) (q+1) := by
    ext y
    simp only [Set.mem_union,mem_ofPred_eq]
    by_cases t : y ∈ jumpOn f (moduleSupport M) (q+1)
    · simp [t]
    rw [thick_actual h m q y ((not_jumpOn f (support_analytic_thickening X.T X.atlas m) y q).mp t)]
  rw [e]
  exact AnalyticSets.union ((absolute_profile (on_support f h m q)).increasing P p)
    (FibreDimension.support_analytic h m _)

theorem thick_finite_on {K : Set Y} (c : IsCompact K)
    (l : ∀ y ∈ K, Bounded X.A (moduleSupport M ∩ Fiber f.base y) q) :
    (thickDimension f M q '' K).Finite := by
  rw [Set.image_congr (show Set.EqOn (thickDimension f M q)
    (absoluteLength ((image f q).obj M)) K from fun y hy => thick_actual h m q y (l y hy))]
  exact (absolute_profile (on_support f h m q)).finite c
end Oka.Grauert.AnalyticSpace.TopDegree
