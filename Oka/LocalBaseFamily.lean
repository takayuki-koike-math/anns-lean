module

public import Oka.LocalBaseFinite

/-! Choices of local regular equations, the cohomology numbers, and the intrinsic obstruction loci for tails. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}

structure Family (D : Thickening S B) where
  equations : ∀ p, Equations S p (maximal D p)
  only : ∀ p, (equations p).closedAt D
  regular : ∀ p, RegularSystem (equations p)

variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (P : Family D)

abbrev level (p : Y) := cohomology u M q c p (P.equations p) 1

def number (p : Y) := Module.finrank ℂ (level u M q c P p)

variable [T2Space X] [T2Space Y] (a : Atlas A)

abbrev beta (p : Y) :=
  LocalAdic.change u M q c p (P.equations p) a (P.only p) 1

variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (d : ℂ →+* Coeff R ⊤) (k : ∀ x, FlatOver u M d x)

include a b hf hM k

theorem tail_iff :
    p ∉ exceptional u M q ↔ ∀ i, q ≤ i → Function.Bijective (beta u M i c P a p) :=
  tail u M q c p (P.equations p) a b hf hM d (P.only p) (P.regular p) (fun x _ => k x)

theorem numbers (h : p ∉ exceptional u M q) :
    number u M q c P p = LocalRank.size D c (Parameter.image u M q) p :=
  dimension u M q c p (P.equations p) a b hf hM d (P.only p)
    (P.regular p) (fun x _ => k x) (((tail_iff u M q c p P a b hf hM d k).mp h q le_rfl).2)

theorem independent (Q : Family D) (h : p ∉ exceptional u M q) :
    number u M q c P p = number u M q c Q p :=
  (numbers u M q c p P a b hf hM d k h).trans (numbers u M q c p Q a b hf hM d k h).symm
end Oka.Grauert.LocalBase
