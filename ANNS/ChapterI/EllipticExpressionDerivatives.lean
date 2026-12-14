module

public import ANNS.ChapterI.EllipticExpressionCore
public import ANNS.ChapterI.EllipticLeadingTerm

/-! # Differentiating a differential expression

Leibniz terms differentiating a coefficient lose one order. The remaining term multiplies the symbol by the selected coordinate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

variable {U : Set (Chart n)}
    {T T' : (Chart n → ℂ) → Chart n → ℂ} {S S' : Chart n → Chart n → ℂ}


theorem Expression.raise (h : Expression U m T S) (hU : IsOpen U) {l : ℕ} (hl : m < l) :
    Expression U l T (fun _ _ ↦ 0) := by
  obtain ⟨c,hc,he,_⟩ := h
  have hw (z : JetIndex n m) : (canonicalWord z.2).length < l := by
    rw [canonicalWord_length]
    have := z.1.isLt
    omega
  apply (Expression.sum Finset.univ (fun z ↦
    Expression.atom hU _ (hw z).le (hc z))).congr
  · intro f hf x hx
    exact (he f hf x hx).symm
  · intro x _ ξ
    apply Finset.sum_eq_zero
    intro z _
    simp [topWord,(hw z).ne]

theorem Expression.derivative (h : Expression U m T S) (hU : IsOpen U) (i : Fin n) :
    Expression U (m+1) (fun f ↦ diff [i] (T f)) (fun x ξ ↦ (ξ i:ℂ) * S x ξ) := by
  obtain ⟨c,hc,he,hp⟩ := h
  have hw (z : JetIndex n m) : (canonicalWord z.2).length ≤ m := by
    rw [canonicalWord_length]
    exact Nat.le_of_lt_succ z.1.isLt
  have hd (z : JetIndex n m) := (Expression.atom hU _ (hw z)
    (diff_smooth hU (hc z) [i])).raise hU (Nat.lt_succ_self m)
  have ha (z : JetIndex n m) := Expression.atom hU (i::canonicalWord z.2)
    (Nat.succ_le_succ (hw z)) (hc z)
  apply (Expression.sum Finset.univ fun z ↦ (hd z).add (ha z)).congr
  · intro f hf
    let g := fun z x ↦ c z x * diff (canonicalWord z.2) f x
    have hg (z) : ContDiffOn ℝ ∞ (g z) U := (hc z).mul (diff_smooth hU hf.contDiffOn _)
    intro x hx
    refine Eq.trans ?_ (diff_congr hU (show EqOn (fun x ↦ ∑ z,g z x) (T f) U from
      fun y hy ↦ (he f hf y hy).symm) [i] hx)
    refine Eq.trans ?_ (diff_sum hU Finset.univ hg [i] hx).symm
    exact Finset.sum_congr rfl fun z _ ↦
      (derivative_mul hU (hc z) (diff_smooth hU hf.contDiffOn _) i x hx).symm
  · intro x hx ξ
    rw [hp x hx ξ,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    simp only [topWord,List.length_cons,List.map_cons,List.prod_cons,Nat.succ.injEq,zero_add]
    split
    · unfold realCovector
      ring
    · simp

end ANNS.EllipticLocal
