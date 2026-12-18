module

public import Oka.ClassChangeSplit
public import Oka.LinkMapDerived
public import Oka.FlatCutFibre

/-! Identification of the analytic restriction map on stalks with the quotient comparison of complexes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)

variable (p) (r : GoodCover R B f Ω l) (b : Atlas B) (hM : Coherent R M)
variable (h : Carries M (pre f O) (l.toFinset.sup Ω)) (hp : p ∈ O) (q : ℕ)
variable (s : List (Coeff S ⊤)) {J K L : Type}

theorem GoodCover.cut_induces :
    let _ := StalkRing.ring D p
    Induces (cochainMap u c Ω l p (Adic.out u M s)) (r.classes u c b hM h hp q)
      (r.classes u c b (M := Adic.Q u M s) (Adic.coherent T M hM _)
        (GoodCover.carries h (Adic.support T M (s.map (pull u.σ ⊤)))) hp q)
      (Adic.toCut u q c p M s) := by
  let _ := StalkRing.ring D p
  exact r.classes_natural u c b q (Adic.out u M s) hM (Adic.coherent T M hM _)
    h (GoodCover.carries h (Adic.support T M (s.map (pull u.σ ⊤)))) hp
end Oka.Grauert.Perfect
