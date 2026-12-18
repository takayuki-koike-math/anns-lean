module

public import Oka.FlatFamilyHighest
public import Oka.LocalBaseOrders

/-! One sufficiently high infinitesimal order tests all degrees for arbitrary point-supported comparison. -/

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

theorem all_cuts (p : Y) (k : FlatAlong u M p d) (q : ℕ) :
    Function.Surjective (beta u M c a b q p) ↔
      ∀ (I : Ideal (stalk S p)) (P : Equations S p I) (o : P.closedAt D) (n : ℕ),
        Function.Bijective (LocalAdic.change u M q c p P a o n) :=
  ⟨fun t _ => change_powers u c d a b hf hM hr p k q t,
    fun h => (h _ (LocalAdic.coordinates D b p) (LocalAdic.coordinates_closed D b p) 1).2⟩

theorem finite_order (p : Y) (k : FlatAlong u M p d) :
    ∃ m : ℕ, ∀ j ≥ m, ∀ q : ℕ,
      Function.Bijective (beta u M c a b q p) ↔
        Function.Surjective (LocalAdic.transition u M q c p (LocalAdic.coordinates D b p) j 1) := by
  obtain ⟨m,t⟩ := LocalBase.stabilized u M c p (LocalAdic.coordinates D b p)
    a b hf hM (LocalAdic.coordinates_closed D b p) 1
  exact ⟨m,fun j hj q => (bijective_iff u c d a b hf hM hr p k q).trans (t j hj q)⟩

theorem test_all_cuts (p : Y) (k : FlatAlong u M p d) :
    ∃ m : ℕ, ∀ j ≥ m, ∀ q : ℕ,
      Function.Surjective (LocalAdic.transition u M q c p (LocalAdic.coordinates D b p) j 1) ↔
        ∀ (I : Ideal (stalk S p)) (P : Equations S p I) (o : P.closedAt D) (n : ℕ),
          Function.Bijective (LocalAdic.change u M q c p P a o n) := by
  obtain ⟨m,t⟩ := finite_order u c d a b hf hM hr p k
  exact ⟨m,fun j hj q => (t j hj q).symm.trans
    ((bijective_iff u c d a b hf hM hr p k q).trans (all_cuts u c d a b hf hM hr p k q))⟩
end Oka.Grauert.FlatFamily
