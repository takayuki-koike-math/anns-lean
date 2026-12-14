module

public import ANNS.ChapterI.HodgeOperators

/-! # Reversing local expressions and taking the conjugate principal symbol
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

namespace ANNS.Hodge
open EllipticLocal CoordinatePDE SmoothFields SmoothPartials

open scoped ComplexConjugate
variable {n r s q m l : ℕ} {U K : Set (Chart n)} {x : Chart n}

namespace Op

variable {P : Op n m} {f g : Chart n → ℂ}


def regrade (h : l = m) (Q : Op n l) : Op n m := h ▸ Q

theorem regrade_act (h : l = m) (Q : Op n l) : (regrade h Q).act = Q.act := by subst m; rfl
theorem regrade_smooth (h : l = m) (Q : Op n l) (U : Set (Chart n)) :
    (regrade h Q).Smooth U = Q.Smooth U := by subst m; rfl
theorem regrade_principal (h : l = m) (Q : Op n l) :
    (regrade h Q).principal = Q.principal := by subst m; rfl

def adj : {m : ℕ} → Op n m → Op n m
  | _, .coeff a => .coeff (fun y ↦ conj (a y))
  | _, .dir i => .comp (.coeff (fun _ ↦ -1)) (.dir i)
  | _, .lower h P => .lower h P.adj
  | _, .plus P Q => .plus P.adj Q.adj
  | _, .comp P Q => regrade (Nat.add_comm _ _) (.comp Q.adj P.adj)
  | _, .total P => .total fun i ↦ (P i).adj

theorem adj_smooth (h : P.Smooth U) : P.adj.Smooth U := by
  induction P with
  | coeff a => exact Complex.conjCLE.contDiff.comp_contDiffOn h
  | dir i => exact ⟨contDiffOn_const,trivial⟩
  | lower _ _ ih => exact ih h
  | plus _ _ ih il => exact ⟨ih h.1,il h.2⟩
  | comp _ _ ih il =>
    rw [adj,regrade_smooth]
    exact ⟨il h.2,ih h.1⟩
  | total _ ih => exact fun i ↦ ih i (h i)

theorem adj_principal (P : Op n m) (y ξ : Chart n) :
    P.adj.principal y ξ = (-1:ℂ)^m * conj (P.principal y ξ) := by
  induction P with
  | coeff a => simp [adj,principal]
  | dir i => simp [adj,principal]
  | lower _ _ _ => simp [adj,principal]
  | plus _ _ ih il => simp only [adj,principal,ih,il,map_add,mul_add]
  | comp _ _ ih il =>
    rw [adj,regrade_principal,principal,principal,ih,il,map_mul,pow_add]
    ring
  | total _ ih =>
    simp only [adj,principal,ih,map_sum,Finset.mul_sum]

end Op

end ANNS.Hodge
