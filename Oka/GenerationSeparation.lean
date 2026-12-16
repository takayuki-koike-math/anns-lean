module

public import Oka.GenerationIdeal
public import Oka.GenerationCriterion

/-! The reduced one-point ideals detect holomorphic separation, even when the ambient ring is nonreduced. Combine with convexity for a Stein criterion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Remmert
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {x y : X} {Z E : Set X} {U P : Opens X}
variable (T : Thickening R A)

theorem single (a : Atlas A) (x y : X) :
    Separates A {y} x ↔ ∃ s : A.Global, A.val s x ≠ A.val s y := by
  constructor
  · rintro ⟨s,h,k⟩
    exact ⟨s,fun e => k (e.trans (h ⟨y,trivial⟩ rfl))⟩
  · rintro ⟨s,h⟩
    let t := s - a.scalars (A.val s y)
    have e (z : X) : A.val t z = A.val s z - A.val s y := by
      simp only [t,Functions.val,map_sub,a.ev_scalars]
    refine ⟨t,?_,by rw [e]; exact sub_ne_zero.mpr h⟩
    rintro ⟨z,hz⟩ (he : z = y)
    subst z
    exact (e y).trans (sub_self _)

def Tests (T : Thickening R A) :=
  ∀ x y : X, x ≠ y → Generated (ideal T {y}) x

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] (a : Atlas A)
include a

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem point_iff (h : x ≠ y) :
    Generated (ideal T {y}) x ↔ ∃ s : A.Global, A.val s x ≠ A.val s y :=
  (ideal_iff T a isClosed_singleton h).trans (single a x y)

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem tests_iff : Tests T ↔ Convexity.Separates A :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h => point_iff T a h

theorem one_point (h : All R univ) : Tests T :=
  fun x y _ => generated_of_epi (h (ideal T {y}) (subset_univ _)
    (Layers.restriction T (a.ideal_coherent (a.analytic_finite (finite_singleton y))))) x

include T in
theorem exceptional_le_failure : Leray.exceptionalSet A ⊆ failure R univ := by
  rintro x ⟨y,e,h⟩
  refine ⟨ideal T {y},subset_univ _,Layers.restriction T
    (a.ideal_coherent (a.analytic_finite (finite_singleton y))),fun d => ?_⟩
  obtain ⟨s,hs⟩ := (point_iff T a (Ne.symm e)).mp d
  exact hs (h s).symm

theorem stein_tests : IsStein A ↔ Convexity.Convex A ∧ Tests T := by
  rw [tests_iff T a,Convexity.stein_iff a]

include T in
theorem stein_iff : IsStein A ↔ Convexity.Convex A ∧ All R univ := by
  refine ⟨fun h => ⟨h.convex,fun _ _ hn => T.theoremA h hn⟩,fun h =>
    (stein_tests T a).mpr ⟨h.1,one_point T a h.2⟩⟩

include T in
theorem stein_finite : IsStein A ↔ All R univ ∧ Leray.DiscreteFinite a := by
  refine ⟨fun h => ⟨((stein_iff T a).mp h).2,?_⟩,fun h =>
    (stein_iff T a).mpr ⟨Leray.convex_of_finite a h.2,h.1⟩⟩
  intro E he d
  let _ := Serre.complexModule a.scalars (A.vanishingIdeal E) 1
  have := h.theoremB (a.ideal_coherent (a.analytic_discrete he (Convexity.isolated d))) Nat.one_pos
  exact Module.Finite.of_surjective (0 : ℂ →ₗ[ℂ] (under (A.vanishingIdeal E)).H 1)
    (fun _ => ⟨0,Subsingleton.elim _ _⟩)
end Oka.Grauert.Generation
