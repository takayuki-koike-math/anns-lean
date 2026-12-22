module

public import ANNS.ChapterIII.EmbeddedPositive
public import ANNS.ChapterIII.BumpSiteRunge

/-! # ANNS III.2.157. Lowering the potential in a singular embedded chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support.Embedded

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}

open ComplexGeometry.AnalyticGeometry.Contraction (sublevel)
open ComplexGeometry.AnalyticGeometry.Exhaustion (Exhausts closed_levels)
variable {s : Ball A} {c d t ε : ℝ} {w u : X → ℝ}
variable {I : Type} {P : I → Ball A} {V : Opens X}

open ANNS.ChapterIII.Bumping.Runge

theorem Ball.Good.runge [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (a : Atlas A) (h : s.Good v) (k : Continuous v) (t : ℝ) :
    Approximates A (sublevel k t ⊓ s.dom) s.dom := by
  apply approximates_on_stein a s.stein inf_le_right
  intro K l i x hx
  have q := (h.shift t).supported
  have j : Continuous (fun y : s.dom => v y.val - t) :=
    (k.comp continuous_subtypeVal).sub continuous_const
  have y := supported_hull q j l (fun _ hy => sub_neg.mpr (i hy).1) x hx
  exact ⟨sub_neg.mp y,x.property⟩

/-- This is the only modification of the original function at each step. -/
def lower (s : Ball A) (ε : ℝ) (v : X → ℝ) := fun x => v x - ε * s.cutoff x

theorem lower_le (s : Ball A) (h : 0 ≤ ε) (v : X → ℝ) : lower s ε v ≤ v :=
  fun x => sub_le_self _ (mul_nonneg h (s.nonneg x))

theorem lower_continuous [T2Space X] (s : Ball A) (ε : ℝ) (k : Continuous v) :
    Continuous (lower s ε v) := k.sub (continuous_const.mul s.continuous)

theorem lower_exhausts [T2Space X] (s : Ball A) (ε : ℝ) (e : Exhausts v) :
    Exhausts (lower s ε v) := by
  intro y
  apply ((e y).union s.compact).closure_of_subset
  intro x hx
  by_cases m : s.cutoff x = 0
  · exact Or.inl (subset_closure (show v x < y by
      simpa only [lower,m,mul_zero,sub_zero] using (show lower s ε v x < y from hx)))
  exact Or.inr (s.subset (s.localized _ m))

theorem lower_cover (j : 0 < ε) (k : Continuous v) (g : Continuous (lower s ε v)) (t : ℝ) :
    sublevel g t = sublevel k t ⊔ (sublevel g t ⊓ s.dom) := by
  ext x
  change lower s ε v x < t ↔ v x < t ∨ lower s ε v x < t ∧ x ∈ s.dom
  constructor
  · intro z
    by_cases b : s.cutoff x = 0
    · exact Or.inl (by simpa only [lower,b,mul_zero,sub_zero] using z)
    exact Or.inr ⟨z,s.localized _ b⟩
  rintro (a|a)
  · exact lt_of_le_of_lt (lower_le _ j.le v x) a
  exact a.1

theorem lower_bumped (j : 0 < ε) (k : Continuous v) (g : Continuous (lower s ε v))
    (a : s.Good v) (b : s.Good (lower s ε v)) (t : ℝ) :
    Bumped A (sublevel k t) (sublevel g t) :=
  Bumped.step (lower_cover j k g t) (b.stein g t) (a.stein k t)

end ANNS.ChapterIII.Bumping.Support.Embedded
