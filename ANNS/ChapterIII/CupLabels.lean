module

public import ANNS.ChapterIII.CupCoefficients

/-! # ANNS III.2, (202)–(203). First vertices and alternating sums over the faces of a labelled simplex -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Function
open scoped Simplicial BigOperators Classical
namespace ANNS.ChapterIII.IntersectionCup

open ANNS.Integral.SimplicialCochains

variable {n m p q r : ℕ}

universe u v
variable {X Y : SSet.{u}} {F : Type v} [Ring F]

open ANNS.Integral.NonnegativeCohomology (cycles boundary boundaries classOf)


variable {I : Type*} (l : X _⦋0⦌ → I)

def head (s : X _⦋n⦌) : I := l (window 0 (by omega) s)

theorem first_skip (i : Fin (n+1)) (s : X _⦋n+1⦌) :
    head l (X.δ i.succ s) = head l s := by
  unfold head
  rw [after_face _ _ (by simp)]

theorem drop_two (s : X _⦋n+2⦌) :
    window 2 (m:=n) (by omega) s = X.δ 0 (X.δ 0 s) := by
  have h := drop (X:=X) (r:=0) (m:=n+1) (n:=n+1) (by omega) s
  rw [window_full] at h
  rw [h,drop (r:=1) (n:=n+1) (by omega)]

theorem alternating (f : Cochain X F n) (s : X _⦋n+1⦌) :
    differential X F n f s = f (X.δ 0 s) -
      ∑ i : Fin (n+1),(-1:ℤ)^i.val • f (X.δ i.succ s) := by
  rw [differential_apply,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,
    neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]

def select (a : I → Cochain X F n) : Cochain X F n := fun s => a (head l s) s

theorem d_select (a : I → Cochain X F n) (s : X _⦋n+1⦌) :
    differential X F n (select l a) s = differential X F n (a (head l s)) s -
      a (head l s) (X.δ 0 s) + a (head l (X.δ 0 s)) (X.δ 0 s) := by
  rw [alternating,alternating]
  simp only [select,first_skip]
  abel

def omitFirst (c : Cochain X F n) : Cochain X F (n+1) := fun s => c (X.δ 0 s)

theorem d_omit (c : Cochain X F n) (s : X _⦋n+2⦌) :
    differential X F (n+1) (omitFirst c) s =
      c (X.δ 0 (X.δ 0 s)) - differential X F n c (X.δ 0 s) := by
  rw [alternating,differential_apply]
  apply congrArg (_ - ·)
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z => (-1:ℤ)^i.val • c z) (SSet.δ_comp_δ_apply (Fin.zero_le i) s)

end ANNS.ChapterIII.IntersectionCup
