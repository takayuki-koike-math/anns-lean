module

public import ANNS.ChapterII.GermContraction

/-! # ANNS II.3.79. The augmented ordered Čech complex for arbitrary families of germs -/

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

theorem contracting (h : iSup U = ⊤) (c : C (allGerms F).obj U (n+1))
    (x : X) (t : Fin (n+2) → ι) (hx : x ∈ meet U t) :
    evalGerm F (coboundary (allGerms F).obj U (n+1) c) x (Fin.cons (pick h x) t)
      (insert_mem h x t hx) =
    evalGerm F c x t hx - evalGerm F
      (coboundary (allGerms F).obj U n (contract F h c)) x t hx := by
  rw [eval_diff,eval_diff,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,
    Finset.sum_neg_distrib,sub_eq_add_neg]
  refine congrArg₂ (· + ·) (eval_congr F c x (drop_insert _ _))
    (congrArg Neg.neg (Finset.sum_congr rfl ?_))
  intro i _
  apply congrArg (fun y : fibre F x ↦ (-1 : ℤ)^i.val • y)
  exact eval_congr F c x (ht := insert_mem h x (t ∘ i.succAbove) (meet_le U i.succAbove t hx))
    (drop_insert_succ _ t i)

theorem allGerms_exact (h : iSup U = ⊤) (c : C (allGerms F).obj U (n+1))
    (hc : coboundary (allGerms F).obj U (n+1) c = 0) :
    coboundary (allGerms F).obj U n (contract F h c) = c := by
  funext t x
  have he := contracting F h c x.val t x.property
  rw [hc] at he
  exact (sub_eq_zero.mp (he.symm.trans (map_zero _))).symm

theorem injective_exact [Injective F] (h : iSup U = ⊤) (c : C F.obj U (n+1))
    (hc : coboundary F.obj U (n+1) c = 0) :
    ∃ b : C F.obj U n, coboundary F.obj U n b = c := by
  let g := coeffMap U (germs F)
  let r := coeffMap U (retract F)
  have hz : coboundary (allGerms F).obj U (n+1) (g.f (n+1) c) = 0 := by
    rw [coboundary_eq] at hc ⊢
    change (complex (allGerms F).obj U).d (n+1) (n+2) (g.f (n+1) c) = 0
    rw [← ConcreteCategory.comp_apply,g.comm,ConcreteCategory.comp_apply]
    exact (congrArg (g.f (n+2)) hc).trans (map_zero _)
  let b := contract F h (n := n) (g.f (n+1) c)
  have hb := allGerms_exact F h (g.f (n+1) c) hz
  refine ⟨r.f n b,?_⟩
  rw [coboundary_eq] at hb ⊢
  change (complex F.obj U).d n (n+1) (r.f n b) = c
  rw [← ConcreteCategory.comp_apply,r.comm,ConcreteCategory.comp_apply]
  refine (congrArg (r.f (n+1)) hb).trans ?_
  funext t
  exact ConcreteCategory.congr_hom
    (congrArg (fun u : F ⟶ F ↦ u.hom.app (op (meet U t))) (germs_retract F)) (c t)

end Comparison

end OrderedCech

end ANNS.ChapterII
