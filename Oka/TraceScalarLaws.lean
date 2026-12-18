module

public import Oka.TraceScalarRestriction

/-! Multiplication on the inverse-image sheaf, including identification with the existing global action. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceScalar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan CompactTrace
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {U V W D : Opens X} {Z : Set X}
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable (i : Z ⊆ D) (a : Coeff R D)

theorem global (a : Coeff R ⊤) :
    actionOn M (show Z ⊆ (⊤ : Opens X) from subset_univ _) a =
      CompactTrace.map Z (Serre.mult M a) := by
  apply hom_ext
  intro U s
  refine (apply_small M _ _ le_top s).trans ?_
  exact onSec_natural Z (Serre.mult M a) U s

theorem one : actionOn M i 1 = 𝟙 _ := by
  apply ext_near i
  intro U j s
  rw [apply_small M i _ j,map_one,one_smul]
  rfl

theorem zero : actionOn M i 0 = 0 := by
  apply ext_near i
  intro U j s
  rw [apply_small M i _ j,map_zero,zero_smul,map_zero]
  rfl

theorem add (b : Coeff R D) :
    actionOn M i (a + b) = actionOn M i a + actionOn M i b := by
  apply ext_near i
  intro U j s
  change _ = aa (actionOn M i a) _ (onSec Z (under M) U s) +
    aa (actionOn M i b) _ (onSec Z (under M) U s)
  rw [apply_small M i _ j,apply_small M i a j,apply_small M i b j,map_add,add_smul,map_add]

theorem mul (b : Coeff R D) :
    actionOn M i (a * b) = actionOn M i b ≫ actionOn M i a := by
  apply ext_near i
  intro U j s
  change _ = aa (actionOn M i a) _ (aa (actionOn M i b) _ (onSec Z (under M) U s))
  rw [apply_small M i b j,apply_small M i a j,apply_small M i _ j,map_mul,mul_smul]
end Oka.Grauert.TraceScalar
