module

public import ANNS.ChapterIII.SurfaceCechEvaluation

/-! # ANNS III.2.141. Normalization of integral 2-cocycles without dividing by a factorial -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.SurfaceDegree

open ANNS.CechCochains ANNS.Integral ANNS.Integral.NonnegativeCohomology

variable {X ι : Type} {U : ι → Set X} {i j k l : ι} {x : X}
set_option backward.defeqAttrib.useBackward true

variable [LinearOrder ι]

def correction (a : Z U) (i j : ι) : ℤ :=
  if i < j then 0 else if i = j then value a.val i i i
    else value a.val i j i + value a.val i i i

def normalized (a : Z U) := shift a (correction a)

theorem increasing (a : Z U) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k)
    (hij : i < j) (hjk : j < k) :
    value (normalized a).val i j k = value a.val i j k := by
  rw [normalized,shift_val _ _ hi hj hk]
  simp only [correction,ite_eq_left hij,ite_eq_left hjk,ite_eq_left (hij.trans hjk),
    sub_zero,add_zero]

theorem diagonal (a : Z U) (i : ι) : correction a i i = value a.val i i i := by
  simp [correction]

theorem adjacent_left (a : Z U) (hi : x ∈ U i) (hj : x ∈ U j) :
    value (normalized a).val i i j = 0 := by
  rw [normalized,shift_val _ _ hi hi hj,sub_self,zero_add,diagonal,repeated_left a hi hj,
    sub_self]

theorem adjacent_right (a : Z U) (hi : x ∈ U i) (hj : x ∈ U j) :
    value (normalized a).val i j j = 0 := by
  rw [normalized,shift_val _ _ hi hj hj,sub_add_cancel,diagonal,repeated_right a hi hj,
    sub_self]

theorem palindrome (a : Z U) (hi : x ∈ U i) (hj : x ∈ U j) :
    value (normalized a).val i j i = 0 := by
  rcases lt_trichotomy i j with e|rfl|e
  · rw [normalized,shift_val _ _ hi hj hi,diagonal,correction,ite_eq_right e.not_gt,
      ite_eq_right e.ne',correction,ite_eq_left e]
    linarith only [reverse_pair a hi hj]
  · exact adjacent_left _ hi hi
  rw [normalized,shift_val _ _ hi hj hi,diagonal,correction,ite_eq_left e,correction,
    ite_eq_right e.not_gt,ite_eq_right e.ne']
  abel

theorem swap_left (a : Z U) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    value (normalized a).val i j k = -value (normalized a).val j i k := by
  have e := relation (normalized a) hi hj hi hk
  rw [adjacent_left a hi hk,palindrome a hi hj] at e
  linarith only [e]

theorem swap_right (a : Z U) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    value (normalized a).val i j k = -value (normalized a).val i k j := by
  have e := relation (normalized a) hi hj hk hj
  rw [palindrome a hj hk,adjacent_right a hi hj] at e
  linarith only [e]

end ANNS.ChapterIII.SurfaceDegree