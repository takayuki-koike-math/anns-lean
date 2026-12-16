module

public import ANNS.ChapterII.DiscontinuousGerms

/-! # ANNS II.3.79. Pointwise contraction on arbitrary indexed covers -/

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

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable (F : AbSheaf X) {U : ι → Opens X} {n : ℕ}

def atPoint {D : Opens X} (x : X) (hx : x ∈ D) :
    S (allGerms F).obj D →+ fibre F x where
  toFun s := s ⟨x,hx⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def evalGerm (c : C (allGerms F).obj U n) (x : X)
    (t : Fin (n+1) → ι) (hx : x ∈ meet U t) : fibre F x :=
  atPoint F x hx (c t)

theorem eval_congr (c : C (allGerms F).obj U n) (x : X)
    {s t : Fin (n+1) → ι} {hs : x ∈ meet U s} {ht : x ∈ meet U t} (e : s = t) :
    evalGerm F c x s hs = evalGerm F c x t ht := by subst t; rfl

theorem eval_diff (c : C (allGerms F).obj U n) (x : X)
    (t : Fin (n+2) → ι) (hx : x ∈ meet U t) :
    evalGerm F (coboundary (allGerms F).obj U n c) x t hx =
    ∑ i : Fin (n+2), (-1 : ℤ)^i.val • evalGerm F c x (t ∘ i.succAbove)
      (meet_le U i.succAbove t hx) := by
  unfold evalGerm
  rw [coboundary_apply,map_sum]
  simp only [map_zsmul]
  rfl

def pick (h : iSup U = ⊤) (x : X) : ι :=
  (Opens.mem_iSup.mp (show x ∈ iSup U from h.ge (show x ∈ (⊤ : Opens X) from trivial))).choose

theorem pick_mem (h : iSup U = ⊤) (x : X) : x ∈ U (pick h x) :=
  (Opens.mem_iSup.mp (show x ∈ iSup U from h.ge (show x ∈ (⊤ : Opens X) from trivial))).choose_spec

theorem insert_mem (h : iSup U = ⊤) (x : X) (t : Fin (n+1) → ι) (hx : x ∈ meet U t) :
    x ∈ meet U (Fin.cons (pick h x) t) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using pick_mem h x
  | succ j => simpa only [Fin.cons_succ] using hx j

def contract (h : iSup U = ⊤) (c : C (allGerms F).obj U (n+1)) :
    C (allGerms F).obj U n :=
  fun t x ↦ evalGerm F c x.val (Fin.cons (pick h x.val) t) (insert_mem h x.val t x.property)

theorem drop_insert (j : ι) (t : Fin (n+1) → ι) :
    Fin.cons j t ∘ (0 : Fin (n+2)).succAbove = t := by
  funext i
  simp

theorem drop_insert_succ (j : ι) (t : Fin (n+2) → ι) (i : Fin (n+2)) :
    Fin.cons j t ∘ i.succ.succAbove = Fin.cons j (t ∘ i.succAbove) := by
  funext k
  cases k using Fin.cases with
  | zero =>
    have he : i.succ.succAbove 0 = 0 := by simp [Fin.succAbove]
    simp [he]
  | succ k => simp [Fin.succ_succAbove_succ]

end Comparison

end OrderedCech

end ANNS.ChapterII
