module

public import ANNS.ChapterIII.CupFaces

/-! # ANNS III.2, (202)–(203). Alexander–Whitney multiplication and the cochain Leibniz rule -/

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

theorem split_sum {G : Type*} [AddCommGroup G] (e : p+q = n)
    (h : Fin (n+2) → G) (a : Fin (p+2) → G) (b : Fin (q+2) → G)
    (l : ∀ (i : Fin (n+2)) j, i.val = (j : Fin (p+1)).val → h i = a j.castSucc)
    (k : ∀ (i : Fin (n+2)) j, i.val = p+1+(j : Fin (q+1)).val → h i = b j.succ)
    (j : a (Fin.last (p+1)) + b 0 = 0) :
    ∑ i,h i = (∑ i,a i) + ∑ i,b i := by
  have t : p+1+(q+1) = n+2 := by omega
  rw [← Fin.sum_congr' h t,Fin.sum_univ_add,Fin.sum_univ_castSucc a,Fin.sum_univ_succ b]
  have u (i : Fin (p+1)) : h (Fin.cast t (Fin.castAdd (q+1) i)) = a i.castSucc := l _ i rfl
  have v (i : Fin (q+1)) : h (Fin.cast t (Fin.natAdd (p+1) i)) = b i.succ := k _ i rfl
  simp only [u,v]
  rw [← add_assoc,add_assoc (∑ i : Fin (p+1),a i.castSucc),j,add_zero]

/-- The overlapping front and back faces, with an explicit equality of degrees. -/
def aw (e : p+q = n) (f : Cochain X F p) (g : Cochain X F q) : Cochain X F n :=
  fun s => f (window 0 (by omega) s) * g (window p e.le s)

theorem leibniz (e : p+q = n) (f : Cochain X F p) (g : Cochain X F q) :
    differential X F n (aw e f g) =
      aw (by omega : (p+1)+q=n+1) (differential X F p f) g +
        (-1:ℤ)^p • aw (by omega : p+(q+1)=n+1) f (differential X F q g) := by
  funext s
  simp only [differential_apply,aw,Pi.add_apply,Pi.smul_apply,Finset.sum_mul,
    Finset.mul_sum,Finset.smul_sum]
  apply split_sum e
  · intro i j h
    rw [inner_face _ i j.castSucc (by simp [h]), before_face e.le i (by omega)]
    rw [smul_mul_assoc]
    simp only [Fin.val_castSucc,h]
  · intro i j h
    rw [after_face _ i (by omega),inner_face e.le i j.succ (by simp; omega)]
    rw [mul_smul_comm,smul_smul,← pow_add]
    have t : i.val = p+j.succ.val := by simp; omega
    simp only [t]
  rw [last (m:=p) (r:=0) (n:=n) (by omega),drop e.le,Fin.val_last,Fin.val_zero,pow_zero,
    one_smul,smul_mul_assoc,pow_succ,mul_neg_one,neg_smul,neg_add_cancel]

end ANNS.ChapterIII.IntersectionCup
