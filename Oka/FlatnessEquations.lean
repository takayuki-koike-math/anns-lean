module

public import Oka.FlatnessStalk
public import Oka.LocalBaseParameters

/-! A test by multiplication in the original source stalk. The sections defining the point need only be local on the target. -/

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


variable (P : LocalAdic.Equations S (f x) (maximal D (f x)))

def pulled : List (stalk R x) :=
  (LocalBase.localGerms P.U P.x P.list).map (pullAt u x)

theorem length : (pulled u x P).length = P.list.length := by
  simp only [pulled,LocalBase.localGerms,List.length_map]

def RegularPull : Prop :=
  let _ := StalkRing.ring T x
  let _ := structureAt d M x
  IsWeaklyRegular (G d M x) (pulled u x P)

include a b in
theorem criterion (hM : M.IsFiniteType) (r : LocalBase.RegularSystem P) :
    FlatOver u M d x ↔ RegularPull u M d x P := by
  let _ := StalkRing.ring D (f x)
  let _ := StalkRing.ring T x
  let _ := StalkRing.isLocal T a x
  let _ := StalkRing.isLocal D b (f x)
  let _ := (pullAt u x).toAlgebra
  let _ := structureAt d M x
  let _ := Module.compHom (G d M x) (pullAt u x)
  let _ := IsScalarTower.of_compHom (stalk S (f x)) (stalk R x) (G d M x)
  let _ : IsLocalHom (algebraMap (stalk S (f x)) (stalk R x)) := local_hom u x a b
  have := StalkRing.noetherian T a x
  have := StalkRing.noetherian D b (f x)
  have := StalkModule.finite d M x hM
  let l := LocalBase.localGerms P.U P.x P.list
  have e : Ideal.ofList l = IsLocalRing.maximalIdeal (stalk S (f x)) :=
    (LocalBase.generated P).trans (maximal_eq D b (f x))
  exact (flat_iff_weak (M := G d M x) (stalk R x) (l := l) r e).trans
    (isWeaklyRegular_map_algebraMap_iff (stalk R x) (G d M x) l).symm
end Oka.Grauert.Flatness
