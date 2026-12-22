module

public import ANNSUedaBridge.HermanBranchMissing

/-! # ANNS III.3.11. The two marked heights and the exponential image of the desired band. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
def markRadius (A d : ℝ) := Real.exp (-2*Real.pi*d/A)
def bandRadius (r : ℝ) := Real.exp (2*Real.pi*(r+3))
def expMargin (A : ℝ) := Real.exp (2*Real.pi*7/A)

theorem mark_pos (A d : ℝ) : 0 < markRadius A d := Real.exp_pos _
theorem bandRadius_pos (r : ℝ) : 0 < bandRadius r := Real.exp_pos _
theorem margin_pos (A : ℝ) : 0 < expMargin A := Real.exp_pos _

theorem Spacious.pos (a : Spacious A d r) : 0 < A := zero_lt_one.trans a.long
theorem Spacious.height (a : Spacious A d r) : 0 < d := by linarith [a.tall]

theorem Spacious.mark_lt (a : Spacious A d r) : markRadius A d < 1 := by
  rw [markRadius,Real.exp_lt_one_iff]
  have p := a.pos
  have q := a.height
  rw [neg_mul,neg_mul,neg_div]
  exact neg_neg_of_pos (by positivity)

theorem bandRadius_one (p : 0 ≤ r) : 1 ≤ bandRadius r :=
  Real.one_le_exp_iff.mpr (by positivity)

theorem margin_one (p : 0 < A) : 1 ≤ expMargin A :=
  Real.one_le_exp_iff.mpr (by positivity)

theorem Spacious.mark_square (a : Spacious A d r) : 0 < 1 - markRadius A d ^ 2 := by
  have j := a.mark_lt
  nlinarith only [j,mark_pos A d]
end Herman
end
end ANNS.ChapterIII.Dynamics
