module

public import Oka.CurveJumpLocus
public import Oka.CurveGrowth

/-! The exact dimension at every infinitesimal order. On a thick fibre the eventual slope is the generic cohomology dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening Cartan Serre Parameter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {T : Thickening R A} {g : Map A B f}
variable (c : Coordinate B) (u : Layers.Lift T (unthick B) g)
variable (M : SheafOfModules.{0} R) (q : ℕ) (a : Atlas A)
variable (h : ∀ p, Regular u M (c.parameter p))
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (hf : ProperSupport f M) (hM : Coherent R M)


abbrev thickNumbers (p : Y) (n : ℕ) :=
  hdim u M (c.parameter p ^ n) q c.atlas.scalars

abbrev correction (p : Y) (n : ℕ) :=
  powerDefect c (Parameter.image u M q) p n

omit [T1Space Y] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem correction_zero (he : excess c u M q p = 0)
    (hs : Coherent B.R (Parameter.image u M q)) (n : ℕ) : correction c u M q p n = 0 := by
  have hi := power_injective c ((defect_eq_zero_iff c hs p).mp he) n
  unfold correction powerDefect
  rw [LinearMap.ker_eq_bot.mpr hi]
  simp

include a h hf hM

theorem thick_formula (p : Y) (n : ℕ) :
    thickNumbers c u M q p n = n * genericNumber c u M q p +
      correction c u M q p n + correction c u M (q+1) p n := by
  have he := stalk_dimension u M _ q a c.atlas ((c.only p).power n) c.atlas.scalars
    (regular_power u M _ (h p) n) (by ext; rfl) hf hM
  unfold reductionDim torsionDim ComplexStalk.Reduction ComplexStalk.Killed at he
  rw [mult_pow,mult_pow] at he
  exact he.trans (congrArg (· + correction c u M (q+1) p n)
    (growth c (coherent c u M q a hf hM) p n).2.2)

theorem eventual_linear (p : Y) : ∃ k : ℕ, ∀ n ≥ k,
    thickNumbers c u M q p n = n * genericNumber c u M q p +
      correction c u M q p k + correction c u M (q+1) p k := by
  obtain ⟨l,hl⟩ := stable_ker c (coherent c u M q a hf hM).1 p
  obtain ⟨r,hr⟩ := stable_ker c (coherent c u M (q+1) a hf hM).1 p
  refine ⟨max l r,fun n hn => ?_⟩
  rw [thick_formula c u M q a h hf hM p n]
  unfold correction powerDefect
  rw [hl n (by omega),hr n (by omega),hl _ (le_max_left l r),hr _ (le_max_right l r)]

theorem thick_regular (hp : p ∉ exceptional c u M a) (n : ℕ) :
    thickNumbers c u M q p n = n * numbers c u M q p := by
  have he := (outside_iff c u M a h hf hM p).mp hp
  have hz (i : ℕ) := correction_zero c u M i (he i) (coherent c u M i a hf hM) n
  rw [thick_formula c u M q a h hf hM p n,hz,hz,add_zero,add_zero,
    (regular_point c u M a h hf hM hp q).1]

end Oka.Grauert.Curve
