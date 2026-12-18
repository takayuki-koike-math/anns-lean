module

public import Oka.CurveInfinitesimal

/-! Euler characteristic multiplies by the length of the infinitesimal base fibre, even at exceptional points. -/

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


def thickEuler (p : Y) (n : ℕ) := alternating (fun i => thickNumbers c u M i p n)

include a h hf hM

theorem thick_euler (p : Y) (n : ℕ) : thickEuler c u M p n = (n : ℤ) * euler c u M p := by
  obtain ⟨U,m,hu,hU⟩ := bounded c u M a hf hM p
  have hz (i : ℕ) (hi : m ≤ i) :
      n * genericNumber c u M i p = 0 ∧ correction c u M i p n = 0 := by
    obtain ⟨hr,he⟩ := hU p hu i hi
    exact ⟨by rw [hr,mul_zero],correction_zero c u M i he (coherent c u M i a hf hM) n⟩
  have h0 := correction_zero c u M 0 (excess_zero c u M h p) (coherent c u M 0 a hf hM) n
  have eq : thickEuler c u M p n = alternating (fun i => n * genericNumber c u M i p) :=
    alternating_cancel (e := fun i => correction c u M i p n)
      (fun i => thick_formula c u M i a h hf hM p n) h0 hz
  rw [eq,euler_eq_rank c u M a h hf hM p,alternating_eq (fun i hi => (hz i hi).1),
    alternating_eq (fun i hi => (hU p hu i hi).1),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_mul,mul_left_comm]

theorem eventual_difference (p : Y) : ∃ k : ℕ, ∀ n ≥ k,
    thickNumbers c u M q p (n+1) = thickNumbers c u M q p n + genericNumber c u M q p := by
  obtain ⟨k,hk⟩ := eventual_linear c u M q a h hf hM p
  refine ⟨k,fun n hn => ?_⟩
  rw [hk (n+1) (by omega),hk n hn,Nat.succ_mul]
  omega

end Oka.Grauert.Curve
