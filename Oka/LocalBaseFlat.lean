module

public import Oka.LocalBaseResolve

/-! Surjectivity detects bijectivity at a point defined on a neighbourhood by regular equations. Flatness in a finite range also suffices. -/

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

include a b hf hM r k in
theorem flat_change (hi : I ≤ maximal D p) :
    Function.Bijective (LocalAdic.change u M q c p P a hp 1) ↔
      Function.Surjective (LocalAdic.change u M q c p P a hp 1) :=
  of_surjective u M q c p P hf hM a b hp hi (of_flat u M c p P hf hM d r k)

include hf hM r k in
omit [LocallyCompactSpace X] [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem in_range (t : ∀ j, q < j → j ≤ q + P.list.length →
    LocalRank.FlatAt D c (Parameter.image u M j) p) :
    Function.Bijective (LocalAdic.change u M q c p P a hp 1) := by
  apply (bijective u M q c p P a hp).mpr
  exact compare_of_flat (openLift u P.U) (localSource (f := f) M P.U)
    q (subScalars P.U c) P.x (of_flat u M c p P hf hM d r k)
    ((LocalBase.regular_iff D P.U P.x P.list).mp r)
    (fun j hj hj' => (image_flat u M j c P.U P.x).mpr (t j hj hj'))

include a b hf hM r k in
theorem of_free (t : ∀ j, q < j → j ≤ q + P.list.length →
    ∃ n, LocalRank.FreeNear (Parameter.image u M j) p n) :
    Function.Bijective (LocalAdic.change u M q c p P a hp 1) :=
  in_range u M q c p P a hf hM d hp r k fun j hj hj' =>
    (LocalRank.flat_iff D c _ p b (grauert_on_support u a b hf hM j)).mpr (t j hj hj')
end Oka.Grauert.LocalBase
