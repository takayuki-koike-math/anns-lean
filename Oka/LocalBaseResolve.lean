module

public import Oka.LocalBaseChart
public import Oka.LocalBaseRestriction

/-! Regular equations on the chart suffice for the derived comparison at the original base point. -/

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

def ExactCuts : Prop :=
  Resolves (openLift u P.U) (localSource (f := f) M P.U) (subScalars P.U c) P.x P.list

variable [T2Space Y] [LocallyCompactSpace Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (d : ℂ →+* Coeff R ⊤)
include hf hM in
theorem of_flat (r : RegularAt D P.U P.x P.list) (k : FlatAlong u M p d) :
    ExactCuts u M c p P := by
  let _ := P.U.isOpen.locallyCompactSpace
  exact resolves_flat (openLift u P.U) (localSource (f := f) M P.U) (subScalars P.U c)
    P.x (subScalars (pre f P.U) d) (hf.restrict P.U) (Open.coherent _ hM)
    ((along u M P.U d P.x).mpr k) ((LocalBase.regular_iff D P.U P.x P.list).mp r)

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [SecondCountableTopology Y] (a : Atlas A) (b : Atlas B)
variable (hp : P.closedAt D)

include a b hf hM in
theorem of_surjective (hi : I ≤ maximal D p) (h : ExactCuts u M c p P) :
    Function.Bijective (LocalAdic.change u M q c p P a hp 1) ↔
      Function.Surjective (LocalAdic.change u M q c p P a hp 1) := by
  let _ := P.U.isOpen.locallyCompactSpace
  let _ := (pre f P.U).isOpen.locallyCompactSpace
  rw [bijective,surjective]
  exact compare_iff (openLift u P.U) (localSource (f := f) M P.U) q (subScalars P.U c) P.x
    (sub_atlas a (pre f P.U)) (sub_atlas b P.U) (hf.restrict P.U) (Open.coherent _ hM)
    h ((P.vanishes_iff D).mpr hi)
end Oka.Grauert.LocalBase
