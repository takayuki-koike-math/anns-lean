module

public import Oka.IdealLocalMaximal

/-! The surjectivity hypothesis passes to any open chart bearing a system of equations supported at the given point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect FlatFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {l m : List (Coeff S ⊤)} {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}

include a b hf hM hr

theorem beta_on_chart (k : FlatAlong u M p d)
    (W : Equations S p (maximal D p)) (j : W.closedAt D) :
    Function.Surjective (FlatFamily.beta u M c a b q p) ↔
      Function.Surjective (FlatFamily.beta (openLift u W.U)
        (localSource (f := f) M W.U) (subScalars W.U c) (sub_atlas a (pre f W.U))
          (sub_atlas b W.U) q W.x) := by
  let _ := W.U.isOpen.locallyCompactSpace
  let _ := (pre f W.U).isOpen.locallyCompactSpace
  have r := FlatFamily.surjective_iff u c d a b hf hM hr p k q
    (LocalAdic.coordinates D b p) W (LocalAdic.coordinates_closed D b p) j 1
  exact (r.trans (LocalBase.surjective u M q c p W a j)).trans
    (beta_iff (openLift u W.U) q (subScalars W.U c) W.x (subScalars (pre f W.U) d)
      (sub_atlas a (pre f W.U)) (sub_atlas b W.U) (hf.restrict W.U)
      (Open.coherent _ hM) (Open.coherent W.U hr)
      ((LocalBase.along u M W.U d W.x).mpr k) W.is_maximal).symm
end Oka.Grauert.IdealFamily
