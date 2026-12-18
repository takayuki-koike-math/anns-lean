module

public import Oka.SmoothCurveDiscrete

/-! A single punctured neighbourhood works simultaneously in all degrees and for every system of local parameters. -/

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

include a b hf hM n

theorem exceptional_near :
    ∀ᶠ y in 𝓝 p, y ≠ p → y ∉ LocalBase.exceptional u M q := by
  have l := locally_finite b P n (LocalBase.analytic u M q b.scalars a b hf hM rfl
    b.coherent) (LocalBase.dense u M q a b hf hM) p
  exact l.mono fun _ h e t => e (h t)

theorem exceptional_discrete : _root_.IsDiscrete (LocalBase.exceptional u M q) :=
  discrete b P n (LocalBase.analytic u M q b.scalars a b hf hM rfl b.coherent)
    (LocalBase.dense u M q a b hf hM)

theorem exceptional_finite {K : Set Y} (h : IsCompact K) :
    (K ∩ LocalBase.exceptional u M q).Finite :=
  finite b P n (LocalBase.analytic u M q b.scalars a b hf hM rfl b.coherent)
    (LocalBase.dense u M q a b hf hM) h

include k

theorem punctured :
    ∀ᶠ y in 𝓝 p, y ≠ p → ∀ Q : Family (unthick B), ∀ i,
      Function.Bijective (beta u M i b.scalars Q a y) ∧
      number u M i b.scalars Q y = LocalRank.size (unthick B) b.scalars
        (Parameter.image u M i) y := by
  filter_upwards [exceptional_near u M 0 p a b hf hM P n] with y hy e Q i
  have t := hy e
  exact ⟨(tail_iff u M 0 b.scalars y Q a b hf hM d k).mp t _ (Nat.zero_le _),
    numbers u M i b.scalars y Q a b hf hM d k
      (fun h => t (decreasing u M i (Nat.zero_le i) h))⟩
end Oka.Grauert.SmoothCurve
