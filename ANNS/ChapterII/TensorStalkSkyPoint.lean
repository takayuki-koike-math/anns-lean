module

public import ANNS.ChapterII.TensorStalkSky
public import ANNS.ChapterII.TensorStalkRepresentatives

/-! # ANNS after II.3.104, Stacks 01CB. The original stalk module is recovered without a choice of neighborhood. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.TensorStalk

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates
open MonoidalCategory
open scoped TensorProduct
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P Q : Modules.Mod X} {x : X}

namespace Sky
variable (x : X) (A : Type u) [AddCommGroup A] [Module (X.presheaf.stalk x) A]

def read (s : sec (supported x A) U) (h : x ∈ U) : A :=
  (show values x A U from s) ⟨h⟩

def constant (U : Opens X) (v : A) : sec (supported x A) U :=
  (show values x A U from fun _ ↦ v)

theorem read_smul (hu : x ∈ U) (r : R X U) (s : sec (supported x A) U) :
    read x A (r • s) hu = germR hu r • read x A s hu := rfl

theorem read_constant (hu : x ∈ U) (v : A) : read x A (constant x A U v) hu = v := rfl

theorem ext {a b : sec (supported x A) U} (h : ∀ hu : x ∈ U, read x A a hu = read x A b hu) :
    a = b := funext (fun hu ↦ h hu.down)

theorem lift_germ (hu : x ∈ U) (s : sec (supported x A) U) :
    germ (supported x A) (show x ∈ (⊤ : Opens X) from trivial)
      (constant x A ⊤ (read x A s hu)) = germ (supported x A) hu s := by
  rw [← germ_res le_top _ hu]
  exact congrArg (germ _ hu) (ext x A (fun _ ↦ rfl))

def lift : A →ₗ[X.presheaf.stalk x] stalk (supported x A) x where
  toFun v := germ _ (show x ∈ (⊤ : Opens X) from trivial) (constant x A ⊤ v)
  map_add' a b := map_add (germ _ (show x ∈ (⊤ : Opens X) from trivial))
    (constant x A ⊤ a) (constant x A ⊤ b)
  map_smul' r a := by
    obtain ⟨U,hu,l,rfl⟩ := X.presheaf.exists_germ_eq r
    have he := lift_germ x A hu (l • constant x A U a)
    rw [read_smul,read_constant,germ_smul] at he
    exact he.trans (congrArg (germR hu l • ·) (lift_germ x A hu (constant x A U a)).symm)

theorem lift_bijective : Function.Bijective (lift x A) := by
  constructor
  · intro a b h
    have hx : x ∈ (⊤ : Opens X) := trivial
    obtain ⟨T,ht,k,l,e⟩ := equal_after hx hx (constant x A ⊤ a) (constant x A ⊤ b) h
    exact congrArg (fun v ↦ read x A v ht) e
  · intro z
    obtain ⟨U,_,hu,s,rfl⟩ := rep (show x ∈ (⊤ : Opens X) from trivial) z
    exact ⟨read x A s hu,lift_germ x A hu s⟩

def equiv : A ≃ₗ[X.presheaf.stalk x] stalk (supported x A) x :=
  LinearEquiv.ofBijective (lift x A) (lift_bijective x A)

theorem equiv_symm_germ (hu : x ∈ U) (s : sec (supported x A) U) :
    (equiv x A).symm (germ _ hu s) = read x A s hu :=
  (equiv x A).symm_apply_eq.mpr (lift_germ x A hu s).symm

end Sky

end ANNS.ChapterII.Ringed.TensorStalk
