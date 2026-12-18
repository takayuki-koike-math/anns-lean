module

public import Oka.MatrixCutClasses
public import Oka.MatrixCutSequence

/-! Translate cohomological cancellation on the Čech complex to injectivity on the actual higher direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)

theorem GoodCover.acts (r : GoodCover R B f Ω l) (b : Atlas B)
    (hM : Coherent R M) (h : Carries M (pre f O) (l.toFinset.sup Ω))
    (hp : p ∈ O) (q : ℕ) (z : stalk S p) :
    let _ := StalkRing.ring D p
    ∀ x, (r.classes u c b hM h hp q).cl (z • x) =
      StalkModule.act z ((r.classes u c b hM h hp q).cl x) := by
  let _ := StalkRing.ring D p
  let H := chart u M Ω l q b h (fun _ hv => r hM hv)
  let F := stalk_classes D c (C := complex u M Ω l) H hp
  let j := (Cech.iso u.σ (injectiveResolution M) q).symm
  dsimp only
  intro x
  exact (congrArg (StalkModule.ofIso c p j)
    (stalk_classes_act D c (C := complex u M Ω l) H hp z x)).trans
      (StalkModule.ofIso_act c p j z (F.cl x))

theorem GoodCover.cancels (r : GoodCover R B f Ω l) (b : Atlas B)
    (hM : Coherent R M) (h : Carries M (pre f O) (l.toFinset.sup Ω))
    (hp : p ∈ O) (q : ℕ) (z : Coeff S ⊤) :
    let _ := StalkRing.ring D p
    Cancels (terms u c Ω l p M) q (StalkRing.global S p z) ↔
      Function.Injective (scale D c (Parameter.image u M q) p z) := by
  let _ := StalkRing.ring D p
  exact (r.classes u c b hM h hp q).regularity _ fun x =>
    (r.acts u c b hM h hp q _ x).trans (global_act c _ p D z _)
end Oka.Grauert.Perfect
