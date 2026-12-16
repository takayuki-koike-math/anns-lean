module

public import ANNS.ChapterII.TensorStalkSheafification

/-! # ANNS after II.3.104, Stacks 01CB. Additive descent from a system of maps on neighborhoods of a point. -/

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

variable {A : pre X} {G : Type*} [AddCommGroup G]

structure AdditiveRule (A : pre X) (x : X) (G : Type*) [AddCommGroup G] where
  val : ∀ {U : Opens X}, x ∈ U → preSec A U →+ G
  res : ∀ {U T : Opens X} (h : T ≤ U) (ht : x ∈ T) (a : preSec A U),
    val ht (preRes h a) = val (h ht) a

namespace AdditiveRule
variable (r : AdditiveRule A x G)

theorem exists_value (z : preStalk A x) :
    ∃ y : G, ∀ {U : Opens X} (hu : x ∈ U) (a : preSec A U), preGerm A hu a = z →
      y = r.val hu a := by
  obtain ⟨T,ht,b,hb⟩ := (groups A).exists_germ_eq z
  refine ⟨r.val ht b,?_⟩
  intro U hu a ha
  obtain ⟨D,hd,l,k,he⟩ := (groups A).germ_eq x ht hu b a (hb.trans ha.symm)
  exact (r.res l.le hd b).symm.trans
    ((congrArg (r.val hd) he).trans (r.res k.le hd a))

def value (z : preStalk A x) := (r.exists_value z).choose

theorem value_germ (hu : x ∈ U) (a : preSec A U) :
    r.value (preGerm A hu a) = r.val hu a :=
  (r.exists_value _).choose_spec hu a rfl

def lift : preStalk A x →+ G where
  toFun := r.value
  map_zero' := by
    have ht : x ∈ (⊤ : Opens X) := trivial
    rw [← map_zero (preGerm A ht),r.value_germ,map_zero]
  map_add' z w := by
    obtain ⟨U,hu,a,rfl⟩ := (groups A).exists_germ_eq z
    obtain ⟨V,k,hv,b,rfl⟩ := (groups A).exists_le_germ_eq w hu
    change r.value (preGerm A hu a + preGerm A hv b) = r.value (preGerm A hu a) + r.value (preGerm A hv b)
    rw [← preGerm_res k hv a,← map_add,r.value_germ,r.value_germ,r.value_germ,map_add]

def descend : stalk ((sheafify X).obj A) x →+ G :=
  r.lift.comp (sheafification A x).inv.hom

theorem descend_germ (hu : x ∈ U) (a : preSec A U) :
    r.descend (germ ((sheafify X).obj A) hu (((Twist.adj X).unit.app A).app (op U) a)) =
      r.val hu a := by
  rw [← sheafification_germ]
  exact (congrArg r.lift (ConcreteCategory.congr_hom (sheafification A x).hom_inv_id
    (preGerm A hu a))).trans (r.value_germ hu a)

end AdditiveRule

end ANNS.ChapterII.Ringed.TensorStalk
