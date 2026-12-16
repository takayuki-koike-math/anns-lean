module

public import ANNS.ChapterII.GoodOpenAcyclic

/-! # ANNS II.3.83. A frame on the intersections of a good cover. -/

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

/-- A flat frame criterion stated entirely in terms of restriction. -/
def RigidOn (V : Opens X) : Prop :=
  ∀ W : Opens X, ∀ i : W ≤ V, ContractibleSpace W → Function.Bijective (res F.obj i)

abbrev model := GX X (S F.obj ⊤)

def frameMap (W : Opens X) : S (model F).obj W →+ S F.obj W := by
  classical
  exact if h : Nonempty W then
    (res F.obj le_top).comp (eval (S F.obj ⊤) (Classical.choice h)) else 0

theorem frameMap_apply (W : Opens X) [PreconnectedSpace W]
    (x : W) (s : S (model F).obj W) :
    frameMap F W s = res F.obj le_top (s.val x) := by
  classical
  rw [frameMap,dite_eq_left (show Nonempty W from ⟨x⟩)]
  exact congrArg (res F.obj le_top)
    (IsLocallyConstant.apply_eq_of_preconnectedSpace (f := s.val) s.property _ x)

theorem sections_empty (W : Opens X) (he : ¬ Nonempty W) (a b : S F.obj W) : a = b := by
  apply TopCat.Sheaf.eq_of_locally_eq' F (fun _ : PEmpty.{u+1} ↦ ⊥) W
    (fun _ ↦ homOfLE bot_le) (fun x hx ↦ (he ⟨x,hx⟩).elim)
  intro e
  exact e.elim

theorem frameMap_res {W D : Opens X} [PreconnectedSpace D] [PreconnectedSpace W]
    (i : D ≤ W) (s : S (model F).obj W) :
    frameMap F D (res (model F).obj i s) = res F.obj i (frameMap F W s) := by
  by_cases h : Nonempty D
  · obtain ⟨x⟩ := h
    rw [frameMap_apply F D x,frameMap_apply F W ⟨x.val,i x.property⟩,res_res]
    rfl
  · exact sections_empty F D h _ _

theorem frameMap_bijective (h : RigidOn F ⊤) (hu : Good U)
    (t : Fin (n+1) → ι) : Function.Bijective (frameMap F (meet U t)) := by
  let := hu.connected n t
  by_cases ht : (meet U t : Set X).Nonempty
  · have hb := h _ le_top (hu.contractible_meet n t ht)
    obtain ⟨x,hx⟩ := ht
    let p : meet U t := ⟨x,hx⟩
    constructor
    · intro a b e
      rw [frameMap_apply F _ p,frameMap_apply F _ p] at e
      apply Subtype.ext
      funext y
      exact (IsLocallyConstant.apply_eq_of_preconnectedSpace (f := a.val) a.property y p).trans
        ((hb.1 e).trans (IsLocallyConstant.apply_eq_of_preconnectedSpace
          (f := b.val) b.property p y))
    · intro a
      obtain ⟨b,hb⟩ := hb.2 a
      exact ⟨⟨fun _ ↦ b,IsLocallyConstant.const b⟩,(frameMap_apply F _ p _).trans hb⟩
  · have he : ¬ Nonempty (meet U t) := fun ⟨y⟩ ↦ ht ⟨y.val,y.property⟩
    exact ⟨fun a b _ ↦ sections_empty (model F) _ he _ _,
      fun _ ↦ ⟨0,sections_empty F _ he _ _⟩⟩

def frameC (U : ι → Opens X) (n : ℕ) : A (model F) U n →+ A F U n where
  toFun a t := frameMap F (meet U t) (a t)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

theorem frameC_d (hu : Good U) (a : A (model F) U n) :
    frameC F U (n+1) (d (model F) U n a) = d F U n (frameC F U n a) := by
  funext t
  change frameMap F _ (coboundary (model F).obj U n a t) = coboundary F.obj U n _ t
  rw [coboundary_apply,coboundary_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let := hu.connected (n+1) t
  let := hu.connected n (t ∘ i.succAbove)
  rw [map_zsmul,frameMap_res]
  rfl

end TopologicalComparison

end OrderedCech

end ANNS.ChapterII
