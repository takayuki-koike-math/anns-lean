module

public import Oka.CutSpaces

/-! A one-coordinate cut. Multiplication by s − t is exact on the parameter series of each cochain term. Exactness one degree higher corrects a lift to a lift by cocycles. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {E F G E' F' G' : Type}
variable [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
variable [AddCommGroup E'] [AddCommGroup F'] [AddCommGroup G']
variable {D : Space E} {D' : Space E'} {T : Space F} {T' : Space F'}
variable {U : Space G} {U' : Space G'}


/-- For a restriction to |s| < 1, the n-th evaluation map sends x to
s^n times the restriction of x. -/
structure Axis (E E' : Type) [AddCommGroup E] [AddCommGroup E'] where
  coord : E →+ E
  term : ℕ → E →+ E'

def prev (x : Grid → E) (p : Grid) : E := if p.2 = 0 then 0 else x (p.1,p.2-1)

variable {A : Axis E E'} {B : Axis F F'} {C : Axis G G'}

def Axis.diff (A : Axis E E') (x : Grid → E) (p : Grid) := A.coord (x p) - prev x p

def Eval (D' : Space E') (A : Axis E E') (x : Grid → E) (y : ℕ → E') :=
  let _ := D'.metric
  ∀ i, HasSum (fun k => A.term k (x (i,k))) (y i)

structure Graph (D : Space E) (D' : Space E') (A : Axis E E') : Prop where
  onto : ∀ y, D'.zero y → ∃ x, D.rapid x ∧ Eval D' A x y
  kernel : ∀ x, D.rapid x → Eval D' A x 0 → ∃ v, D.rapid v ∧ x = A.diff v
  vanishes : ∀ x, D.rapid x → Eval D' A (A.diff x) 0
  growth : ∀ x, D.rapid x → D.rapid (A.diff x)
  injective : ∀ x, D.rapid x → A.diff x = 0 → x = 0

/-- A map commuting with multiplication by the coordinate. -/
structure Arrow (D : Space E) (T : Space F) (A : Axis E E') (B : Axis F F')
    (f : E →+ F) : Prop where
  cont : D.cont T f
  linear : D.linear T f
  comm : ∀ x, f (A.coord x) = B.coord (f x)

variable {f : E →+ F} {f' : E' →+ F'} {g : F →+ G}

theorem Arrow.diff (a : Arrow D T A B f) (x : Grid → E) :
    (fun p => f (A.diff x p)) = B.diff (fun p => f (x p)) := by
  funext p
  simp only [Axis.diff,prev,map_sub,a.comm]
  split <;> simp

theorem Eval.sub {x z : Grid → E} {y w : ℕ → E'}
    (h : Eval D' A x y) (k : Eval D' A z w) :
    Eval D' A (fun p => x p - z p) (y-w) := by
  let _ := D'.metric
  let _ := D'.add
  intro i
  simp only [map_sub]
  exact (h i).sub (k i)

theorem Eval.map {x : Grid → E} {y : ℕ → E'} (h : Eval D' A x y)
    (hc : D'.cont T' f') (he : ∀ n u, f' (A.term n u) = B.term n (f u)) :
    Eval T' B (fun p => f (x p)) (fun i => f' (y i)) := by
  let _ := D'.metric
  let _ := T'.metric
  intro i
  simpa only [Function.comp_def,he] using (h i).map f' hc

/-- No condition about estimates on the kernel of f is assumed. -/
theorem graph_kernel (a : Arrow D T A B f) (b : Arrow T U B C g)
    (h : Graph D D' A) (k : Graph T T' B)
    (inj : ∀ x, U.rapid x → C.diff x = 0 → x = 0)
    (hf : D'.cont T' f') (he : ∀ n u, f' (A.term n u) = B.term n (f u))
    (sq : ∀ x, g (f x) = 0) (onto : ∀ y, g y = 0 → ∃ x, f x = y)
    {y : ℕ → E'} (hy : D'.zero y) (cy : ∀ i, f' (y i) = 0) :
    ∃ x, D.rapid x ∧ Eval D' A x y ∧ ∀ p, f (x p) = 0 := by
  obtain ⟨u,hu,ev⟩ := h.onto y hy
  have zero : Eval T' B (fun p => f (u p)) 0 := by
    rw [← show (fun i => f' (y i)) = 0 from funext cy]
    exact ev.map hf he
  obtain ⟨v,hv,eq⟩ := k.kernel _ (hu.map a.cont a.linear) zero
  have hv0 : (fun p => g (v p)) = 0 := by
    apply inj _ (hv.map b.cont b.linear)
    rw [← b.diff,← eq]
    exact funext (fun p => sq _)
  obtain ⟨w,hw,hw'⟩ := Space.preimage a.cont a.linear b.cont b.linear sq onto hv
    (fun p => congrFun hv0 p)
  refine ⟨_,hu.sub (h.growth w hw),?_,?_⟩
  · simpa only [sub_zero] using ev.sub (h.vanishes w hw)
  · intro p
    have hh := congrFun (a.diff w) p
    rw [show (fun p => f (w p)) = v from funext hw'] at hh
    rw [map_sub,hh,← eq,sub_self]

/-- Terminal case of the descending induction. -/
theorem graph_top {y : ℕ → E'} (h : Graph D D' A) (hy : D'.zero y)
    (hz : ∀ x, f x = 0) :
    ∃ x, D.rapid x ∧ Eval D' A x y ∧ ∀ p, f (x p) = 0 := by
  obtain ⟨x,hx,he⟩ := h.onto y hy
  exact ⟨x,hx,he,fun _ => hz _⟩

end Oka.Grauert.Cut
