module

public import Oka.RegularSource
public import Oka.RegularHom

/-! Relative flatness and regularity over the base at a source point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.RegularSequence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {z w : Coeff S ⊤} {l m : List (Coeff S ⊤)}

variable (d : ℂ →+* Coeff R ⊤) (x : X)

def FlatOver : Prop :=
  let _ := StalkRing.ring D (f x)
  let _ := structureAt d M x
  let _ := Module.compHom (G d M x) (pullAt u x)
  Module.Flat (stalk S (f x)) (G d M x)

def WeakOver (l : List (Coeff S ⊤)) : Prop :=
  let _ := StalkRing.ring D (f x)
  let _ := structureAt d M x
  let _ := Module.compHom (G d M x) (pullAt u x)
  IsWeaklyRegular (G d M x) (l.map (global S (f x)))

theorem over_iff : WeakOver u M d x l ↔ Weak T d x M (l.map (pull u.σ ⊤)) := by
  let _ := StalkRing.ring D (f x)
  let _ := StalkRing.ring T x
  let _ := (pullAt u x).toAlgebra
  let _ := structureAt d M x
  let _ := Module.compHom (G d M x) (pullAt u x)
  let _ := IsScalarTower.of_compHom (stalk S (f x)) (stalk R x) (G d M x)
  have h : (l.map (global S (f x))).map (algebraMap (stalk S (f x)) (stalk R x)) =
      (l.map (pull u.σ ⊤)).map (global R x) := by
    rw [List.map_map,List.map_map]
    exact congrArg (fun t => l.map t) (funext (pullAt_global u x))
  have k := isWeaklyRegular_map_algebraMap_iff (stalk R x) (G d M x) (l.map (global S (f x)))
  rw [h] at k
  exact k.symm

theorem weak_of_flat (e : FlatOver u M d x) (r : BaseRegular D (f x) l) :
    WeakOver u M d x l := by
  let _ := StalkRing.ring D (f x)
  let _ := structureAt d M x
  let _ := Module.compHom (G d M x) (pullAt u x)
  let _ : Module.Flat (stalk S (f x)) (G d M x) := e
  exact on_flat (M := G d M x) (l := l.map (global S (f x))) r

theorem regular_iff : RegularOn u M l ↔ ∀ y, WeakOver u M d y l :=
  (on_stalks u M d).trans (forall_congr' fun y => (over_iff u M d y).symm)

theorem regular_of_flat (e : ∀ y, FlatOver u M d y) (r : ∀ y, BaseRegular D (f y) l) :
    RegularOn u M l :=
  (regular_iff u M d).mpr (fun y => weak_of_flat u M d y (e y) (r y))
end Oka.Grauert.RegularSequence
