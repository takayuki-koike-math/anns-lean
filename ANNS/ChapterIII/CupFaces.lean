module

public import ANNS.ChapterIII.CupSegments

/-! # ANNS III.2, (202)–(203). The face identities for front and back restrictions in any simplicial set -/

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

def window (r : ℕ) (h : r + m ≤ n) (s : X _⦋n⦌) : X _⦋m⦌ :=
  X.map (interval r h).op s

theorem before_face (h : r+m ≤ n) (i : Fin (n+2)) (t : i.val ≤ r) (s : X _⦋n+1⦌) :
    window r h (X.δ i s) = window (r+1) (m:=m) (by omega) s := by
  have e := congrArg (fun f : ⦋m⦌ ⟶ ⦋n+1⦌ =>
    X.map f.op s) (before h i t)
  simp only [op_comp,Functor.map_comp,types_comp_apply] at e
  exact e

theorem after_face (h : r+m ≤ n) (i : Fin (n+2)) (t : r+m < i.val) (s : X _⦋n+1⦌) :
    window r h (X.δ i s) = window r (m:=m) (by omega) s := by
  have e := congrArg (fun f : ⦋m⦌ ⟶ ⦋n+1⦌ => X.map f.op s) (after h i t)
  simp only [op_comp,Functor.map_comp,types_comp_apply] at e
  exact e

theorem inner_face (h : r+m ≤ n) (i : Fin (n+2)) (j : Fin (m+2)) (t : i.val = r+j.val)
    (s : X _⦋n+1⦌) :
    window r h (X.δ i s) = X.δ j (window r (m:=m+1) (by omega) s) := by
  have e := congrArg (fun f : ⦋m⦌ ⟶ ⦋n+1⦌ => X.map f.op s) (inside h i j t)
  simp only [op_comp,Functor.map_comp,types_comp_apply] at e
  exact e

theorem window_full (s : X _⦋n⦌) : window 0 (m:=n) (by omega) s = s := by
  have e : interval 0 (m:=n) (n:=n) (by omega) = 𝟙 _ := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext z
    apply Fin.ext
    exact Nat.zero_add z.val
  rw [window,e,op_id,X.map_id]
  rfl

theorem drop (h : r+m ≤ n) (s : X _⦋n+1⦌) :
    X.δ (0 : Fin (m+2)) (window r (by omega) s) = window (r+1) (by omega) s := by
  rw [← inner_face h ⟨r,by omega⟩ 0 (by simp),before_face h _ (by simp)]

theorem last (h : r+m ≤ n) (s : X _⦋n+1⦌) :
    X.δ (Fin.last (m+1)) (window r (by omega) s) = window r (by omega) s := by
  rw [← inner_face h ⟨r+(m+1),by omega⟩ _ (by simp),after_face h _ (by simp)]

end ANNS.ChapterIII.IntersectionCup
