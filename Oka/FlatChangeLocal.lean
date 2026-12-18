module

public import Oka.FlatChangeEquations

/-! Surjectivity for every power of a point-supported system, tested on the original stalk. -/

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
variable {J K L : Type} {H : Ideal (stalk S p)}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
variable (a : Atlas A) (b : Atlas B) (hM : Coherent R M)
variable (ht : let _ := StalkRing.ring D p
               TermFlat (terms u c Ω l p M))
variable (hs : ∀ i, SteinOpen A (Ω i))
variable (h : Carries M (pre f O) (l.toFinset.sup Ω)) (hp : p ∈ O)
include b hM ht hs h hp

theorem lift_powers (q : ℕ) (P : Equations S p H) (only : P.closedAt D) (n : ℕ) :
    let _ := StalkRing.ring D p
    ∀ {F : (J → stalk S p) →ₗ[stalk S p] (K → stalk S p)}
      {G : (K → stalk S p) →ₗ[stalk S p] (L → stalk S p)},
    Presents (terms u c Ω l p M) q ⊥ F G →
      (Function.Surjective (LocalAdic.change u M q c p P a only n) ↔ KernelLift (H ^ n) G) := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.ring (openThick D P.U) P.x
  have r : GoodCover (Open.ring (pre f P.U) R) (onOpen B P.U) (Locality.part f P.U)
      (pieces (pre f P.U) Ω) l :=
    good_open_cover T g P.U hs
  have z := (openTranslation u M Ω l c P.U P.x).flat ht
  dsimp only
  intro F G m
  have w := (openTranslation u M Ω l c P.U P.x).test m
  have j := r.lift_compare (openLift u P.U) P.x (subScalars P.U c) (sub_atlas b P.U)
    (Open.coherent _ hM) (restrict_carries P.U h) (show P.x ∈ down P.U O from hp) q
    (mixed P.list n) z w
  exact (LocalBase.chart_surjective u M q c p P a only n).trans
    (j.trans (kernelLift_congr (powers_transport D P n)))
end Oka.Grauert.Perfect
