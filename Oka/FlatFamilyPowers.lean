module

public import Oka.FlatFamilyPowerLaw

/-! Surjectivity on the closed fibre implies bijectivity for every system supported at the same point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FlatFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase _root_.Oka.Grauert.Perfect
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S))
variable {J K : Type}
include a b hf hM hr

theorem change_powers (p : Y) (k : FlatAlong u M p d) (q : ℕ)
    (e : Function.Surjective (beta u M c a b q p))
    {H : Ideal (stalk S p)} (P : Equations S p H) (only : P.closedAt D) (n : ℕ) :
    Function.Bijective (LocalAdic.change u M q c p P a only n) := by
  let _ := StalkRing.ring D p
  obtain ⟨J,K,_,_,G,l⟩ := power_law u c d a b hf hM hr p k q
  have r := (l _ (LocalAdic.coordinates D b p) (LocalAdic.coordinates_closed D b p) 1).1.mp e
  rw [pow_one] at r
  exact (l _ P only n).2 r

theorem bijective_iff (p : Y) (k : FlatAlong u M p d) (q : ℕ) :
    Function.Bijective (beta u M c a b q p) ↔ Function.Surjective (beta u M c a b q p) :=
  ⟨fun t => t.2,fun t => change_powers u c d a b hf hM hr p k q t
    (LocalAdic.coordinates D b p) (LocalAdic.coordinates_closed D b p) 1⟩

theorem surjective_iff (p : Y) (k : FlatAlong u M p d) (q : ℕ)
    {H : Ideal (stalk S p)} (P Q : Equations S p H) (o : P.closedAt D) (o' : Q.closedAt D)
    (n : ℕ) :
    Function.Surjective (LocalAdic.change u M q c p P a o n) ↔
      Function.Surjective (LocalAdic.change u M q c p Q a o' n) := by
  let _ := StalkRing.ring D p
  obtain ⟨J,K,_,_,G,l⟩ := power_law u c d a b hf hM hr p k q
  exact (l _ P o n).1.trans (l _ Q o' n).1.symm
end Oka.Grauert.FlatFamily
