module

public import Oka.LocalBaseTransport
public import Oka.LocalBasePull

/-! Open restriction preserves and reflects relative flatness on every fibre and flatness of each higher direct image. -/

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
variable {V W : Opens Y} (U : Opens Y)

variable (d : ℂ →+* Coeff R ⊤)

theorem relative (x : pre f U) :
    FlatOver (openLift u U) (localSource (f := f) M U) (subScalars (pre f U) d) x ↔
      FlatOver u M d x.val := by
  let _ := StalkRing.ring (openThick D U) (part f U x)
  let _ := StalkRing.ring D (f x.val)
  let _ := structureAt d M x.val
  let _ := structureAt (subScalars (pre f U) d) (localSource (f := f) M U) x
  let _ := Module.compHom (G d M x.val) (pullAt u x.val)
  let _ := Module.compHom
    (G (subScalars (pre f U) d) (localSource (f := f) M U) x) (pullAt (openLift u U) x)
  exact flat_congr (StalkRing.fromOpen S U (part f U x))
    (StalkModule.fromOpen d M (pre f U) x).toAddEquiv (action_restrict u M U x d)

theorem along (y : U) :
    FlatAlong (openLift u U) (localSource (f := f) M U) y (subScalars (pre f U) d) ↔
      FlatAlong u M y.val d := by
  constructor
  · intro h x e
    let t : pre f U := ⟨x,show f x ∈ U from e.symm ▸ y.property⟩
    exact (relative u M U d t).mp (h t (Subtype.ext e))
  · intro h x e
    exact (relative u M U d x).mpr (h x.val (congrArg Subtype.val e))

theorem image_flat (y : U) :
    LocalRank.FlatAt (openThick D U) (subScalars U c) (Locality.localImage u M q U) y ↔
      LocalRank.FlatAt D c (Parameter.image u M q) y.val := by
  let _ := StalkRing.ring D y.val
  let _ := StalkRing.ring (openThick D U) y
  let _ := structureAt c (Parameter.image u M q) y.val
  let _ := structureAt (subScalars U c) (Locality.localImage u M q U) y
  exact flat_congr (StalkRing.fromOpen S U y)
    (imageOpen u M q c U y).toAddEquiv (imageOpen_act u M q c U y)
end Oka.Grauert.LocalBase
