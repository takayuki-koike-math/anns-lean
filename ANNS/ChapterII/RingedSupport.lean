module

public import ANNS.ChapterII.RingedFiniteFlat
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule

/-! # II.3.105. A section of a free sheaf is locally supported on finitely many basis vectors -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}
variable {N : Modules.Mod X} {ι : Type u} {P : ι → Opens X}

open Descent.Frame

namespace Twist
open MonoidalCategory
open scoped TensorProduct

variable {A B : pre X}

open scoped Classical
open SheafOfModules
variable {I : Type u} {U : Opens X}

abbrev ringAt (X : RingedSpace.{u}) (U : Opens X) := (ring X).over U
abbrev localFree (U : Opens X) (I : Type u) := free (R := ringAt X U) I

def project (U : Opens X) (s : Finset I) :
    localFree U I ⟶ localFree U s :=
  Sigma.desc (fun i ↦ if h : i ∈ s then ιFree ⟨i,h⟩ else 0)

def includeFree (U : Opens X) (s : Finset I) : localFree U s ⟶ localFree U I :=
  freeMap Subtype.val

def cut (U : Opens X) (s : Finset I) : localFree U I ⟶ localFree U I :=
  project U s ≫ includeFree U s

theorem gen_cut {s : Finset I} (i : I) (h : i ∈ s) :
    ιFree i ≫ cut U s = ιFree i := by
  unfold cut project
  rw [← Category.assoc]
  erw [Sigma.ι_comp_desc,dite_eq_left h]
  exact ιFree_freeMap _ _

def supported (U : Opens X) (I : Type u) : (localFree U I).val.Submodule where
  obj V := {
    carrier := {x | ∃ s : Finset I, ∀ t : Finset I, s ⊆ t → (cut U t).val.app V x = x}
    zero_mem' := ⟨∅,fun _ _ ↦ map_zero _⟩
    add_mem' := by
      rintro x y ⟨s,hs⟩ ⟨t,ht⟩
      exact ⟨s ∪ t,fun d hd ↦ ((cut U d).val.app V).hom.map_add x y |>.trans
        (congrArg₂ (· + ·) (hs d (Finset.subset_union_left.trans hd))
          (ht d (Finset.subset_union_right.trans hd)))⟩
    smul_mem' := by
      rintro r x ⟨s,hs⟩
      exact ⟨s,fun t ht ↦ (((cut U t).val.app V).hom.map_smul r x).trans
        (congrArg (r • ·) (hs t ht))⟩ }
  map := by
    rintro V W k x ⟨s,hs⟩
    exact ⟨s,fun t ht ↦ (PresheafOfModules.naturality_apply (cut U t).val k x).trans
      (congrArg ((localFree U I).val.map k) (hs t ht))⟩

def gen (U : Opens X) (i : I) :
    (unit (ringAt X U)).val ⟶ (supported U I).toPresheafOfModules where
  app V := ModuleCat.ofHom <| ((ιFree (R := ringAt X U) i).val.app V).hom.codRestrict
    ((supported U I).obj V) (fun x ↦ ⟨{i},fun s hs ↦ by
      have h := gen_cut (U := U) i (hs (Finset.mem_singleton_self i))
      exact congrArg (fun f ↦ f.val.app V x) h⟩)
  naturality := by
    intro V W k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (PresheafOfModules.naturality_apply
      (ιFree (R := ringAt X U) i).val k x)

end Twist
end Descent
end ANNS.ChapterII.Ringed
