module

public import ANNS.ChapterIII.CupIntegralLift

/-! # ANNS III.2, (202)–(203). Ordered products of integral two-classes and their periods -/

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

variable {K : Type*}

/-- The two Stokes identities and the Čech logarithm identity for one factor. -/
def Descent (z : Z X ℤ 2) (w : Cochain X F (n+2)) (v : Cochain X F n) : Prop :=
  ∃ (a : I → Cochain X F (n+1)) (b : I → I → Cochain X F n),
    (∀ s,w s = differential X F (n+1) (a (head l s)) s) ∧
    (∀ s : X _⦋n+2⦌, a (head l s) (X.δ 0 s) - a (head l (X.δ 0 s)) (X.δ 0 s) =
      differential X F n (b (head l s) (head l (X.δ 0 s))) (X.δ 0 s)) ∧
    (∀ s,tripleTerm l b s = (z.val (window 0 (by omega) s) : F) * v (X.δ 0 (X.δ 0 s)))

theorem lift_step {z : Z X ℤ 2} {t : Z X ℤ n}
    {w : Cochain X F (n+2)} {v : Cochain X F n}
    (h : Descent l z w v) (hv : Lifts t v) :
    Lifts (multiplyZ (Nat.add_comm 2 n) z t) w := by
  obtain ⟨a,b,d,e,r⟩ := h
  apply ((lift_cast z).mul hv (Nat.add_comm 2 n)).change (select l a - edgeTerm l b)
  exact cup_step l w v _ a b d e r

def zProduct (z : K → Z X ℤ 2) (ks : List K) : Z X ℤ (2*ks.length) :=
  List.rec (motive:=fun ks => Z X ℤ (2*ks.length)) (unity X ℤ)
    (fun k ls y => multiplyZ (Nat.add_comm 2 (2*ls.length)) (z k) y) ks

def cupProduct (c : K → Cohomology X ℤ 2) (ks : List K) : Cohomology X ℤ (2*ks.length) :=
  List.rec (motive:=fun ks => Cohomology X ℤ (2*ks.length)) (proj X ℤ 0 (unity X ℤ))
    (fun k ls y => cup (Nat.add_comm 2 (2*ls.length)) (c k) y) ks

theorem proj_product (z : K → Z X ℤ 2) (ks : List K) :
    proj X ℤ _ (zProduct z ks) = cupProduct (proj X ℤ 2 ∘ z) ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change proj X ℤ _ (multiplyZ (Nat.add_comm 2 _) (z k) (zProduct z ks)) =
      cup (Nat.add_comm 2 _) (proj X ℤ 2 (z k)) (cupProduct (proj X ℤ 2 ∘ z) ks)
    rw [← cup_proj,ih]

theorem lift_periods (z : K → Z X ℤ 2) (w : (ks : List K) → Cochain X F (2*ks.length))
    (base : ∀ s,w [] s = 1)
    (step : ∀ k ks,Descent l (z k) (w (k::ks)) (w ks)) (ks : List K) :
    Lifts (zProduct z ks) (w ks) := by
  induction ks with
  | nil =>
    have h : w [] = fun _ => 1 := funext base
    rw [h]
    exact lift_unity X F
  | cons k ks ih =>
    exact lift_step l (step k ks) ih

end ANNS.ChapterIII.IntersectionCup
