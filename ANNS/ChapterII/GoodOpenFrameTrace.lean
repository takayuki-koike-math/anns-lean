module

public import ANNS.ChapterII.GoodOpenFrameAcyclic

/-! # ANNS II.3.83. From local frames on the ambient space to acyclic open restrictions. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace TopologicalComparison

open Comparison Comparison.Trace CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 1100000

variable {U : ι → Opens X} {n : ℕ} (F : AbSheaf X)

variable (V : Opens X)

def openSections (W : Opens (TopCat.of (V : Set X))) :
    S F.obj (liftOpen V W) →+ S (Trace.inv V F).obj W :=
  (res _ (trace_lift V W).ge).comp (onSec V F (liftOpen V W))

theorem openSections_bijective (W : Opens (TopCat.of (V : Set X))) :
    Function.Bijective (openSections F V W) :=
  (Along.res_bijective_eq (trace_lift V W).symm _).comp
    (FrechetCech.bijective_onSec F (lift_le V W))

theorem openSections_res {D W : Opens (TopCat.of (V : Set X))}
    (i : D ≤ W) (a : S F.obj (liftOpen V W)) :
    res (Trace.inv V F).obj i (openSections F V W a) =
      openSections F V D (res F.obj (show liftOpen V D ≤ liftOpen V W from Set.image_mono i) a) := by
  simp only [openSections,AddMonoidHom.comp_apply,onSec_res,res_res]

theorem rigid_trace (h : RigidOn F V) : RigidOn (Trace.inv V F) ⊤ := by
  intro W i hc
  have he : liftOpen V ⊤ = V := le_antisymm (lift_le V ⊤)
    (fun x hx ↦ ⟨⟨x,hx⟩,trivial,rfl⟩)
  have j : liftOpen V W ≤ liftOpen V ⊤ := Set.image_mono i
  have hb : Function.Bijective (res F.obj j) := by
    have h' : RigidOn F (liftOpen V ⊤) := he.symm ▸ h
    exact h' _ j ((dropToOpen V W).contractibleSpace_iff.mpr hc)
  constructor
  · intro a b eq
    obtain ⟨x,rfl⟩ := (openSections_bijective F V ⊤).2 a
    obtain ⟨y,rfl⟩ := (openSections_bijective F V ⊤).2 b
    rw [openSections_res,openSections_res] at eq
    exact congrArg _ (hb.1 ((openSections_bijective F V W).1 eq))
  · intro a
    obtain ⟨x,rfl⟩ := (openSections_bijective F V W).2 a
    obtain ⟨y,rfl⟩ := hb.2 x
    exact ⟨_,openSections_res F V i y⟩

theorem rigid_open_positive [T2Space (TopCat.of (V : Set X))]
    [ParacompactSpace (TopCat.of (V : Set X))]
    [ContractibleSpace (TopCat.of (V : Set X))] (h : RigidOn F V)
    (hr : GoodRefinements (TopCat.of (V : Set X))) (n : ℕ) :
    Subsingleton (Sheaf.H'.{u} F (n+1) V) := by
  have := frame_positive _ (rigid_trace F V h) hr n
  exact (Along.theta_bijective V F (n+1)).1.subsingleton

end TopologicalComparison

end OrderedCech

end ANNS.ChapterII
