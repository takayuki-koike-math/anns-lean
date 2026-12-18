module

public import Oka.FlatnessResidue
public import Oka.RegularAlong
public import Oka.RegularSystem

/-! Locality of the induced map of analytic local rings, with explicit algebra and scalar tower. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Flatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {z w : Coeff S ⊤} {l m : List (Coeff S ⊤)}
variable (d : ℂ →+* Coeff R ⊤) (x : X) (a : Atlas A) (b : Atlas B)

open scoped TensorProduct


include a b in
theorem local_hom :
    let _ := StalkRing.ring D (f x)
    let _ := StalkRing.ring T x
    IsLocalHom (pullAt u x) := by
  let _ := StalkRing.ring D (f x)
  let _ := StalkRing.ring T x
  let _ := StalkRing.isLocal T a x
  let _ := StalkRing.isLocal D b (f x)
  apply ((IsLocalRing.local_hom_tfae (pullAt u x)).out 1 5).mpr
  rw [← maximal_eq T a x,← maximal_eq D b (f x)]
  exact local_pullAt u x

def MaximalTest : Prop :=
  let _ := StalkRing.ring D (f x)
  let _ := structureAt d M x
  let _ := Module.compHom (G d M x) (pullAt u x)
  Function.Injective ((maximal D (f x)).subtype.lTensor (G d M x))
end Oka.Grauert.Flatness
