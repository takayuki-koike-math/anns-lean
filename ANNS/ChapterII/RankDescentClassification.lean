module

public import ANNS.ChapterII.RankDescentTransport

/-! # ANNS II.3.103. Locally free modules of fixed rank and nonabelian cocycles modulo changes of frames. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.RankDescent

open Modules Descent Descent.Frame
open Matrix
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P : Modules.Mod X} {r s t : ℕ}

abbrev OfRank (X : RingedSpace.{u}) (r : ℕ) := {M : Modules.Mod X // Rank M r}

def isoRelation (X : RingedSpace.{u}) (r : ℕ) : Setoid (OfRank X r) where
  r M N := Nonempty (M.val ≅ N.val)
  iseqv := {
    refl M := ⟨Iso.refl M.val⟩
    symm := fun ⟨a⟩ ↦ ⟨a.symm⟩
    trans := fun ⟨a⟩ ⟨b⟩ ↦ ⟨a ≪≫ b⟩ }

def gaugeRelation (X : RingedSpace.{u}) (r : ℕ) : Setoid (Cocycle X r) where
  r A B := Nonempty (A.Gauge B)
  iseqv := {
    refl A := (A.iso_iff A).mp ⟨Iso.refl _⟩
    symm := fun {A B} h ↦ (B.iso_iff A).mp (((A.iso_iff B).mpr h).map Iso.symm)
    trans := fun {A B C} h k ↦ by
      obtain ⟨a⟩ := (A.iso_iff B).mpr h
      obtain ⟨b⟩ := (B.iso_iff C).mpr k
      exact (A.iso_iff C).mp ⟨a ≪≫ b⟩ }

def Classes (X : RingedSpace.{u}) (r : ℕ) := Quotient (isoRelation X r)
def Cocycles (X : RingedSpace.{u}) (r : ℕ) := Quotient (gaugeRelation X r)

def ofModule (h : Rank M r) : Classes X r := Quotient.mk (isoRelation X r) ⟨M,h⟩
def ofCocycle (A : Cocycle X r) : Cocycles X r := Quotient.mk (gaugeRelation X r) A

theorem module_eq (h : Rank M r) (k : Rank N r) :
    ofModule h = ofModule k ↔ Nonempty (M ≅ N) :=
  Quotient.eq

theorem cocycle_eq (A B : Cocycle X r) :
    ofCocycle A = ofCocycle B ↔ Nonempty (A.Gauge B) :=
  Quotient.eq

/-- The comparison in the paragraphs following Definition II.3.103. -/
def classification (X : RingedSpace.{u}) (r : ℕ) : Classes X r ≃ Cocycles X r where
  toFun := Quotient.lift (s := isoRelation X r)
    (fun x ↦ ofCocycle (Frames.ofRank x.property).transition)
    (fun a b h ↦ (cocycle_eq _ _).mpr
      (((Frames.ofRank a.property).iso_iff (Frames.ofRank b.property)).mp h))
  invFun := Quotient.lift (s := gaugeRelation X r) (fun A ↦ ofModule A.rank)
    (fun A B h ↦ (module_eq _ _).mpr ((A.iso_iff B).mpr h))
  left_inv x := by
    refine Quotient.inductionOn x ?_
    intro a
    exact (module_eq _ _).mpr ⟨(Frames.ofRank a.property).recovery.symm⟩
  right_inv y := by
    refine Quotient.inductionOn y ?_
    intro A
    change ofCocycle (Frames.ofRank A.rank).transition = ofCocycle A
    have he := (cocycle_eq _ _).mpr
      (((Frames.ofRank A.rank).iso_iff A.frames).mp ⟨Iso.refl _⟩)
    rwa [A.recovers] at he

theorem classification_apply (b : Frames M r) :
    classification X r (ofModule b.rank) = ofCocycle b.transition :=
  (cocycle_eq _ _).mpr (((Frames.ofRank b.rank).iso_iff b).mp ⟨Iso.refl _⟩)

theorem classification_symm (A : Cocycle X r) :
    (classification X r).symm (ofCocycle A) = ofModule A.rank := rfl

end ANNS.ChapterII.Ringed.RankDescent
