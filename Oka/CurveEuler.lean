module

public import Oka.AlternatingNumbers

/-! Euler characteristic of the analytic fibres is locally constant, including at the jumping points. -/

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


/-- The alternating sum is over ordinary sheaf cohomology, with the scalar action of the base. -/
def euler (p : Y) := alternating (fun i => numbers c u M i p)

include a hf hM

omit [T1Space Y] in
theorem uniform_rank (p : Y) :
    ∃ V : Opens Y, p ∈ V ∧ ∀ y ∈ V, ∀ i, genericNumber c u M i y = genericNumber c u M i p := by
  obtain ⟨U,m,hu,hU⟩ := bounded c u M a hf hM p
  have e : ∀ᶠ y in 𝓝 p, ∀ i : Fin m, genericNumber c u M i y = genericNumber c u M i p :=
    eventually_all.mpr (fun i => (IsLocallyConstant.iff_eventually_eq _).mp
      (generic_locally_constant c u M i a hf hM) p)
  obtain ⟨P,hP,ho,hx⟩ := mem_nhds_iff.mp e
  refine ⟨U ⊓ ⟨P,ho⟩,⟨hu,hx⟩,?_⟩
  intro y hy i
  by_cases hi : i < m
  · exact hP hy.2 ⟨i,hi⟩
  exact (hU y hy.1 i (le_of_not_gt hi)).1.trans (hU p hu i (le_of_not_gt hi)).1.symm

include h

theorem euler_eq_rank (p : Y) :
    euler c u M p = alternating (fun i => genericNumber c u M i p) := by
  obtain ⟨U,m,hu,hU⟩ := bounded c u M a hf hM p
  exact alternating_cancel (e := fun i => excess c u M i p)
    (fun i => jump_formula c u M i a h hf hM p) (excess_zero c u M h p) (hU p hu)

theorem euler_locally_constant : IsLocallyConstant (euler c u M) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  obtain ⟨V,hv,he⟩ := uniform_rank c u M a hf hM p
  filter_upwards [V.isOpen.mem_nhds hv] with y hy
  rw [euler_eq_rank c u M a h hf hM y,euler_eq_rank c u M a h hf hM p]
  exact congrArg alternating (funext (he y hy))

theorem euler_constant [PreconnectedSpace Y] (p y : Y) : euler c u M p = euler c u M y :=
  (euler_locally_constant c u M a h hf hM).apply_eq_of_preconnectedSpace p y

end Oka.Grauert.Curve
