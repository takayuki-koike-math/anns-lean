module

public import Oka.SmoothCurvePunctured

/-! Upper semicontinuity and analytic jump sets in every single degree on an arbitrary smooth curve, using local equations throughout. -/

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

theorem upper :
    ∀ᶠ y in 𝓝 p, number u M q b.scalars P y ≤ number u M q b.scalars P p := by
  have le := size_le u M q b.scalars p P a b hf hM d k n rfl
  filter_upwards [punctured u M p a b hf hM P d k n,
    LocalRank.upper (unthick B) b.scalars _ b rfl (grauert_on_support u a b hf hM q) p]
    with y e hy
  by_cases t : y = p
  · exact t ▸ le_rfl
  rw [(e t P q).2]
  exact hy.trans le

theorem jump (j : ℕ) :
    AnalyticSubset B {y | j ≤ number u M q b.scalars P y} := by
  apply analytic_iff_equations.mpr
  intro x
  have r := analytic_iff_equations.mp (LocalRank.analytic (unthick B) b.scalars _
    b rfl (grauert_on_support u a b hf hM q) j) x
  by_cases e : j ≤ number u M q b.scalars P x
  · apply (r.union (b.equations_point x)).congr
    filter_upwards [punctured u M x a b hf hM P d k n] with y h
    rcases eq_or_ne y x with rfl | t
    · exact iff_of_true (Or.inr rfl) e
    · simp only [mem_union,mem_singleton_iff,mem_ofPred_eq,(h t P q).2,or_iff_left t]
  · apply (EquationsAt.empty B x).congr
    filter_upwards [upper u M q x a b hf hM P d k n] with y h
    exact iff_of_false (notMem_empty _) (fun t => e (t.trans h))

theorem semicontinuity : UpperSemicontinuous (number u M q b.scalars P) := by
  refine upperSemicontinuous_iff_isOpen_preimage.mpr fun j => ?_
  simpa only [Set.compl_ofPred,Set.preimage,Set.mem_Iio,not_le] using
    (jump u M q a b hf hM P d k n j).closed.isOpen_compl
end Oka.Grauert.SmoothCurve
