module

public import Oka.TopFibreIntrinsic

/-! Jet growth of the closed fibre cohomology detects local freeness in top degree even over nonreduced bases. Failure gives a strict deficit at every sufficiently large order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TopFibre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily LocalRank CohomologicalDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)
variable (ht : Adic.AtMost u q p (moduleSupport M))
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (hD : ∀ V, Function.Injective (D.map V))
variable (bound : ∀ y : Y, CohomologicalDimension.relative M y a hf ≤ q)

variable (le : relative M p a hf ≤ q)

include a b hf hM hc le

theorem length_bound (n : ℕ) :
    length u q c p d M n ≤ ClosedFibre.h u M c d q p * ringLength D c p n := by
  rw [length_eq u q c p d a b hf,closed_eq u q c d a b hf]
  exact estimate u M q c p a b hf hM hc le n

theorem cofinal_orders :
    FreeNear (Parameter.image u M q) p (ClosedFibre.h u M c d q p) ↔
      ∀ k, ∃ n ≥ k, length u q c p d M n =
        ClosedFibre.h u M c d q p * ringLength D c p n := by
  rw [closed_eq u q c d a b hf]
  simp only [length_eq u q c p d a b hf]
  exact cofinal u M q c p a b hf hM hc le

theorem every_order :
    FreeNear (Parameter.image u M q) p (ClosedFibre.h u M c d q p) ↔
      ∀ n, length u q c p d M n = ClosedFibre.h u M c d q p * ringLength D c p n := by
  constructor
  · intro h n
    rw [length_eq u q c p d a b hf]
    exact equality u M q c p a b hf hM hc le _ h n
  intro h
  exact (cofinal_orders u q c p d a b hf hM hc le).mpr fun k => ⟨k,le_rfl,h k⟩

theorem deficit :
    (¬ FreeNear (Parameter.image u M q) p (ClosedFibre.h u M c d q p)) ↔
      ∃ k, ∀ n ≥ k, length u q c p d M n <
        ClosedFibre.h u M c d q p * ringLength D c p n := by
  rw [cofinal_orders u q c p d a b hf hM hc le]
  push Not
  exact exists_congr fun _ => forall_congr' fun n => forall_congr' fun _ =>
    ⟨fun e => lt_of_le_of_ne (length_bound u q c p d a b hf hM hc le n) e,ne_of_lt⟩
end Oka.Grauert.TopFibre
