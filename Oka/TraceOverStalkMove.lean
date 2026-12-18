module

public import Oka.TraceOverStalkPoint

/-! The point map on traces identifies with the ambient one at the same point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceOver
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Cartan ClosedSupport TopCat.Presheaf
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (i : TopCat.of X ⟶ TopCat.of Y) {F F₁ F₂ : AbSheaf Y} {G G₁ G₂ : AbSheaf X}
variable (v : F ⟶ (directAb i).obj G) {U V : Opens Y}
variable {Z : Set X} {W : Set Y} (t : Set.MapsTo i Z W)

open CompactTrace

theorem move_germ (z : Z) (x : ↥(stalk (C := AddCommGrpCat.{0}) F.obj (i z.val))) :
    point (cut i t) (move i v t) z ((onStalk W F (cut i t z)).hom x) =
      (onStalk Z G z).hom (point i v z.val x) := by
  obtain ⟨U,h,s,rfl⟩ := exists_germ_eq F.obj x
  erw [onStalk_germ W F (cut i t z) h s,point_germ,point_germ,onStalk_germ,onSec_map]
  rfl

theorem move_bijective (z : Z) (e : Function.Bijective (point i v z.val)) :
    Function.Bijective (point (cut i t) (move i v t) z) := by
  have a := (ConcreteCategory.isIso_iff_bijective (onStalk W F (cut i t z)).hom).mp inferInstance
  have b := (ConcreteCategory.isIso_iff_bijective (onStalk Z G z).hom).mp inferInstance
  have eq : (point (cut i t) (move i v t) z) ∘ (onStalk W F (cut i t z)).hom =
      (onStalk Z G z).hom ∘ (point i v z.val) := funext (move_germ i v t z)
  constructor
  · intro m n d
    obtain ⟨m,rfl⟩ := a.2 m
    obtain ⟨n,rfl⟩ := a.2 n
    exact congrArg _ ((b.comp e).1 (by rw [← eq]; exact d))
  · intro m
    obtain ⟨n,rfl⟩ := (b.comp e).2 m
    exact ⟨_,congrFun eq n⟩

theorem move_iso (j : Topology.IsInducing (cut i t)) (s : Function.Surjective (cut i t))
    (e : ∀ z : Z, Function.Bijective (point i v z.val)) :
    IsIso (move i v t) :=
  iso _ _ j s (fun z => move_bijective i v t z (e z))
end Oka.Grauert.TraceOver
