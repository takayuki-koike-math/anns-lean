module

public import ANNS.ChapterII.RankDescentTranspose
public import ANNS.ChapterII.RankDescentClassification
public import ANNS.ChapterII.RankDescentEvaluation

/-! # ANNS II.3.103. Agreement with the Čech classification of invertible modules, entry by entry. -/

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

open OrderedCech.Comparison

def Triv.lineFrame (e : Triv M U 1) : Frame M U := by
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun V ↦
      ((e.coord V.unop.hom.le).trans (singleton V.unop.left)).toModuleIso) ?_)
  intro B D f
  ext x
  exact e.res B.unop.hom.le f.unop.left.le x 0

def Frames.line (b : Frames M 1) : Framing M := ⟨b.I,b.U,b.cover,fun i ↦ (b.e i).lineFrame⟩

theorem Triv.line_change (e : Triv M U 1) (f : Triv M V 1) (h : T ≤ U) (k : T ≤ V) :
    coeff e.lineFrame f.lineFrame h k = (e.change f h k).val 0 0 := by
  rw [Triv.change_eq,Triv.matrix_basis]
  have he : (fun _ : Fin 1 ↦ (1 : R X T)) = Pi.single 0 1 := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp [hi]
  change e.coord h ((f.coord k).symm (fun _ ↦ 1)) 0 =
    e.coord h ((f.coord k).symm (Pi.single 0 1)) 0
  rw [he]

theorem Cocycle.line_transition (A : Cocycle X 1) (i j : A.I) (h : T ≤ A.U i) (k : T ≤ A.U j) :
    A.frames.line.atlas.g i j h k = (A.g i j h k).val 0 0 := by
  refine (congrArg (fun z ↦ (unitSection X T z).toMul.val)
    (A.frames.line.edge_a i j h k)).trans ?_
  exact ((A.basis i).line_change (A.basis j) h k).trans
    (congrArg (fun m ↦ (m : GLr 1 T).val 0 0) (A.change_g i j h k))

def pic (X : RingedSpace.{u}) : Classes X 1 ≃ Pic X := Equiv.refl _

def lineClassification (X : RingedSpace.{u}) : Cocycles X 1 ≃ Global (units X) 1 :=
  (classification X 1).symm.trans ((pic X).trans (remark_3_104 X).toEquiv)

theorem lineClassification_apply (A : Cocycle X 1) :
    lineClassification X (ofCocycle A) = A.frames.line.atlas.cech :=
  remark_3_104_apply A.rank A.frames.line

theorem lineClassification_class (b : Frames M 1) :
    lineClassification X (ofCocycle b.transition) = remark_3_104 X (lineClass M b.rank) := by
  rw [← classification_apply,lineClassification,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

end ANNS.ChapterII.Ringed.RankDescent
