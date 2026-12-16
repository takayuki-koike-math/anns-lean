module

public import ANNS.ChapterII.RankDescentRecovery

/-! # ANNS II.3.103. Transport of rank and invariance of transition functions. -/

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

def localIso (w : M ≅ N) (T : Opens X) : sec M T ≃ₗ[R X T] sec N T :=
  ((SheafOfModules.evaluation.{u} (ring X) (op T)).mapIso w).toLinearEquiv

def Triv.transport (e : Triv N U r) (w : M ≅ N) : Triv M U r where
  coord {_} h := (localIso w _).trans (e.coord h)
  res h k a i := by
    refine Eq.trans (congrArg (fun b ↦ e.coord (k.trans h) b i)
      (PresheafOfModules.naturality_apply w.hom.val (homOfLE k).op a)) ?_
    exact e.res h k _ i

theorem Triv.transport_change (e : Triv N U r) (f : Triv N V r) (w : M ≅ N)
    (h : T ≤ U) (k : T ≤ V) :
    (e.transport w).change (f.transport w) h k = e.change f h k := by
  apply act_ext
  intro x
  rw [change_apply,change_apply,transport,transport,LinearEquiv.trans_apply,
    LinearEquiv.symm_trans_apply,LinearEquiv.apply_symm_apply]

def Frames.transport (b : Frames N r) (w : M ≅ N) : Frames M r :=
  ⟨b.I,b.U,b.cover,fun i ↦ (b.e i).transport w⟩

theorem rank_of_iso (u : M ≅ N) (h : Rank N r) : Rank M r :=
  ((Frames.ofRank h).transport u).rank

theorem rank_iff_glued :
    Rank M r ↔ ∃ A : Cocycle X r, Nonempty (M ≅ A.moduleSheaf) := by
  constructor
  · intro h
    exact ⟨(Frames.ofRank h).transition,⟨(Frames.ofRank h).recovery⟩⟩
  · rintro ⟨A,⟨u⟩⟩
    exact rank_of_iso u A.rank

def Frames.dual (b : Frames M r) : Frames (InternalHom.dual M) r :=
  ⟨b.I,b.U,b.cover,fun i ↦
    Triv.reindex ((b.e i).toChart.dualChart) Equiv.ulift⟩

theorem dual_rank (h : Rank M r) : Rank (InternalHom.dual M) r :=
  (Frames.ofRank h).dual.rank

end ANNS.ChapterII.Ringed.RankDescent
