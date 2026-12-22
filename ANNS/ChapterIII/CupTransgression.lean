module

public import ANNS.ChapterIII.CupLabels

/-! # ANNS III.2, (202)–(203). A two-step transgression including the sign of the edge correction -/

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

def edgeTerm (b : I → I → Cochain X F n) : Cochain X F (n+1) :=
  select l (fun i => omitFirst (select l (b i)))

def tripleTerm (b : I → I → Cochain X F n) (s : X _⦋n+2⦌) : F :=
  let i := head l s
  let j := head l (X.δ 0 s)
  let k := head l (X.δ 0 (X.δ 0 s))
  let t := X.δ 0 (X.δ 0 s)
  b j k t - b i k t + b i j t

theorem d_edgeTerm (b : I → I → Cochain X F n) (s : X _⦋n+2⦌) :
    differential X F (n+1) (edgeTerm l b) s = tripleTerm l b s -
      differential X F n (b (head l s) (head l (X.δ 0 s))) (X.δ 0 s) := by
  unfold edgeTerm
  rw [d_select]
  dsimp only
  rw [d_omit,d_select]
  simp only [tripleTerm,omitFirst,select]
  abel

/-- Stokes data for a closed form together with its local primitive and
the primitive of its change on overlaps. No choice of integral lifts is
implicit in the hypotheses. -/
theorem transgression (w : Cochain X F (n+2)) (a : I → Cochain X F (n+1))
    (b : I → I → Cochain X F n)
    (d : ∀ s, w s = differential X F (n+1) (a (head l s)) s)
    (e : ∀ s : X _⦋n+2⦌, a (head l s) (X.δ 0 s) - a (head l (X.δ 0 s)) (X.δ 0 s) =
      differential X F n (b (head l s) (head l (X.δ 0 s))) (X.δ 0 s)) :
    w - tripleTerm l b = differential X F (n+1) (select l a - edgeTerm l b) := by
  funext s
  rw [map_sub,Pi.sub_apply,Pi.sub_apply,d_edgeTerm,← e,d_select,d]
  abel

theorem cup_step (w : Cochain X F (n+2)) (v : Cochain X F n) (z : Cochain X F 2)
    (a : I → Cochain X F (n+1)) (b : I → I → Cochain X F n)
    (d : ∀ s,w s = differential X F (n+1) (a (head l s)) s)
    (e : ∀ s : X _⦋n+2⦌, a (head l s) (X.δ 0 s) - a (head l (X.δ 0 s)) (X.δ 0 s) =
      differential X F n (b (head l s) (head l (X.δ 0 s))) (X.δ 0 s))
    (t : ∀ s, tripleTerm l b s = z (window 0 (by omega) s) * v (X.δ 0 (X.δ 0 s))) :
    w - aw (Nat.add_comm 2 n) z v = differential X F (n+1) (select l a - edgeTerm l b) := by
  rw [← transgression l w a b d e]
  apply congrArg (w - ·)
  funext s
  rw [aw,drop_two,t]

end ANNS.ChapterIII.IntersectionCup
