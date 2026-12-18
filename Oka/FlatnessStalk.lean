module

public import Oka.FlatnessLocal

/-! Relative flatness of finite type analytic sheaves. The maximal-ideal test applies on all bases, the regular-sequence test at smooth points. -/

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


variable (hM : M.IsFiniteType)
include a b hM

theorem stalk_iff :
    FlatOver u M d x ↔ MaximalTest u M d x := by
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
  unfold MaximalTest
  dsimp only
  rw [maximal_eq D b (f x)]
  exact flat_iff_maximal (R := stalk S (f x)) (M := G d M x) (stalk R x)

theorem flat_of_parameters (s : Spans D (f x) l) (w : WeakOver u M d x l) :
    FlatOver u M d x := by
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
  exact flat_of_weak (M := G d M x) (l := l.map (global S (f x)))
    (stalk R x) w (Eq.trans s (maximal_eq D b (f x)))

theorem parameters_iff (s : Spans D (f x) l) (r : BaseRegular D (f x) l) :
    FlatOver u M d x ↔ WeakOver u M d x l :=
  ⟨fun h => weak_of_flat u M d x h r,flat_of_parameters u M d x a b hM s⟩

theorem along_iff (s : Spans D p l) (r : BaseRegular D p l) :
    FlatAlong u M p d ↔ Along u M p d l :=
  ⟨fun h => along_flat u M p d h r,
    fun h y hy => flat_of_parameters u M d y a b hM (hy.symm ▸ s) (h y hy)⟩
end Oka.Grauert.Flatness
