module

public import Oka.SmoothCurveConstancy

/-! The jump set of comparison in a prescribed degree, and the union over a tail of degrees, are closed discrete analytic sets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SmoothCurve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence LocalBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {g : Map A B f}
variable (u : Layers.Lift T (unthick B) g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (P : Family (unthick B)) (d : ℂ →+* Coeff R ⊤) (k : ∀ x, FlatOver u M d x)
variable (n : ∀ y, (P.equations y).list.length = 1)

include a b hf hM k n

theorem failure_eq :
    {y | ¬ Function.Bijective (beta u M q b.scalars P a y)} =
      {y | ¬ ∃ r, LocalRank.FreeNear (Parameter.image u M (q+1)) y r} := by
  ext y
  exact (beta_iff u M q b.scalars y P a b hf hM d k n).not

theorem failure_analytic :
    AnalyticSubset B {y | ¬ Function.Bijective (beta u M q b.scalars P a y)} := by
  rw [failure_eq u M q a b hf hM P d k n]
  exact LocalRank.nonfree (unthick B) b.scalars _ b rfl b.coherent
    (grauert_on_support u a b hf hM _)

theorem failure_discrete :
    _root_.IsDiscrete {y | ¬ Function.Bijective (beta u M q b.scalars P a y)} := by
  rw [failure_eq u M q a b hf hM P d k n]
  exact (exceptional_discrete u M q a b hf hM P n).mono
    fun _ h => ⟨q+1,Nat.lt_succ_self q,h⟩

omit n in
theorem tail_failure :
    {y | ∃ i ≥ q, ¬ Function.Bijective (beta u M i b.scalars P a y)} =
      LocalBase.exceptional u M q := by
  ext y
  rw [mem_ofPred_eq,← not_forall_not]
  simp only [not_and,not_not]
  exact (tail_iff u M q b.scalars y P a b hf hM d k).symm.not.trans not_not

theorem tail_discrete :
    _root_.IsDiscrete {y | ∃ i ≥ q, ¬ Function.Bijective (beta u M i b.scalars P a y)} := by
  rw [tail_failure u M q a b hf hM P d k]
  exact exceptional_discrete u M q a b hf hM P n
end Oka.Grauert.SmoothCurve
