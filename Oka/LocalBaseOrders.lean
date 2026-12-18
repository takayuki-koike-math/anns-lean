module

public import Oka.LocalBaseChange
public import Oka.LocalFibreRank

/-! All the tests for surjectivity onto the closed fibre stabilize at one finite order simultaneously for every degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {I : Ideal (stalk S p)} (P : Equations S p I)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (d : ℂ →+* Coeff R ⊤) (hp : P.closedAt D)
variable (r : RegularAt D P.U P.x P.list) (k : FlatAlong u M p d)

include a b hf hM

theorem stabilized (n : ℕ) :
    ∃ m : ℕ, ∀ j ≥ m, ∀ q : ℕ,
      Function.Surjective (LocalAdic.change u M q c p P a hp n) ↔
        Function.Surjective (transition u M q c p P j n) := by
  obtain ⟨m,t⟩ := finite_test u M c p P a hp b hf hM n
  refine ⟨m,fun j hj i => ?_⟩
  rw [← LinearMap.range_eq_top,← LinearMap.range_eq_top,
    LocalAdic.change_range,(t j hj i).1,(t j hj i).2]

theorem all_orders_iff (n : ℕ) :
    Function.Surjective (LocalAdic.change u M q c p P a hp n) ↔
    ∀ j, Function.Surjective (transition u M q c p P j n) := by
  refine ⟨?_,fun h => ?_⟩
  · intro h j
    rw [← LinearMap.range_eq_top,LocalAdic.change_range] at h
    rw [← LinearMap.range_eq_top,← top_le_iff,← h]
    exact (LocalAdic.extend u M q c p P a hp n).trans (liftable_le u M q c p P j n)
  · obtain ⟨m,t⟩ := stabilized u M c p P a b hf hM hp n
    exact (t m le_rfl q).mpr (h m)

include r k in
theorem finite_order (hi : I ≤ maximal D p) :
    ∃ m : ℕ, ∀ j ≥ m, ∀ i : ℕ,
      Function.Bijective (LocalAdic.change u M i c p P a hp 1) ↔
        Function.Surjective (transition u M i c p P j 1) := by
  obtain ⟨m,t⟩ := stabilized u M c p P a b hf hM hp 1
  exact ⟨m,fun j hj i =>
    (flat_change u M i c p P a b hf hM d hp r k hi).trans (t j hj i)⟩
end Oka.Grauert.LocalBase
