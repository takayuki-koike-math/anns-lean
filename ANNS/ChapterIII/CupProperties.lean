module

public import ANNS.ChapterIII.CupCohomology

/-! # ANNS III.2, (202)–(203). Naturality for all simplicial maps and associativity in cohomology -/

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


theorem nested (e : r + m ≤ n) (h : q + p ≤ m) (s : X _⦋n⦌) :
    window q h (window r e s) = window (r+q) (m:=p) (by omega) s := by
  have a : interval q h ≫ interval r e = interval (r+q) (by omega) := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    apply Fin.ext
    exact (Nat.add_assoc r q i.val).symm
  have b := congrArg (fun f : ⦋p⦌ ⟶ ⦋n⦌ => X.map f.op s) a
  simp only [op_comp,Functor.map_comp,types_comp_apply] at b
  exact b

variable {a b : ℕ}

theorem aw_assoc (e : p+q=a) (t : a+r=n) (i : q+r=b) (j : p+b=n)
    (f : Cochain X F p) (g : Cochain X F q) (h : Cochain X F r) :
    aw t (aw e f g) h = aw j f (aw i g h) := by
  funext s
  subst a
  simp only [aw,nested,zero_add,add_zero,mul_assoc]

theorem aw_pull (e : p+q=n) (f : Cochain Y F p) (g : Cochain Y F q) (l : X ⟶ Y) :
    pullback F l n (aw e f g) = aw e (pullback F l p f) (pullback F l q g) := by
  funext s
  have h {m : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) :
      Y.map k.op (l.app _ s) = l.app _ (X.map k.op s) :=
    (congrArg (fun f => f s) (l.naturality k.op)).symm
  change f (Y.map _ _) * g (Y.map _ _) = _
  rw [h,h]
  rfl

theorem cup_assoc (e : p+q=a) (t : a+r=n) (i : q+r=b) (j : p+b=n)
    (f : Cohomology X F p) (g : Cohomology X F q) (h : Cohomology X F r) :
    cup t (cup e f g) h = cup j f (cup i g h) := by
  obtain ⟨f,rfl⟩ := (B X F p).mkQ_surjective f
  obtain ⟨g,rfl⟩ := (B X F q).mkQ_surjective g
  obtain ⟨h,rfl⟩ := (B X F r).mkQ_surjective h
  exact congrArg (proj X F n) (show multiplyZ t (multiplyZ e f g) h =
    multiplyZ j f (multiplyZ i g h) from Subtype.ext (aw_assoc e t i j f.val g.val h.val))

def pullZ (l : X ⟶ Y) (f : Z Y F p) : Z X F p :=
  ⟨pullback F l p f.val,by
    change differential X F p _ = 0
    rw [← pullback_differential,show differential Y F p f.val = 0 from f.property,map_zero]⟩

theorem cup_pull (e : p+q=n) (f : Cohomology Y F p) (g : Cohomology Y F q)
    (l : X ⟶ Y) :
    cohomologyPullback F l n (cup e f g) =
      cup e (cohomologyPullback F l p f) (cohomologyPullback F l q g) := by
  obtain ⟨f,rfl⟩ := (B Y F p).mkQ_surjective f
  obtain ⟨g,rfl⟩ := (B Y F q).mkQ_surjective g
  exact congrArg (proj X F n) (show pullZ l (multiplyZ e f g) =
    multiplyZ e (pullZ l f) (pullZ l g) from Subtype.ext (aw_pull e f.val g.val l))

end ANNS.ChapterIII.IntersectionCup
