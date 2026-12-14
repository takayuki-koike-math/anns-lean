module

public import ANNS.ChapterI.EllipticDistributionClassical
public import ANNS.ChapterI.EllipticExpressionTranspose
public import ANNS.ChapterI.EllipticExpressionBessel
public import ANNS.ChapterI.EllipticMetricBlocks

/-! # Local differential expressions for the Hodge complex

A rectangular operator is built from scalar entries. Each entry remembers the order bound, so that the symbol of a lower order summand is zero.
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


inductive Op (n : ℕ) : ℕ → Type where
  | coeff (a : Chart n → ℂ) : Op n 0
  | dir (i : Fin n) : Op n 1
  | lower {m l : ℕ} (h : m < l) (P : Op n m) : Op n l
  | plus {m : ℕ} (P Q : Op n m) : Op n m
  | comp {m l : ℕ} (P : Op n l) (Q : Op n m) : Op n (m+l)
  | total {k m : ℕ} (P : Fin k → Op n m) : Op n m

namespace Op

def act : {m : ℕ} → Op n m → (Chart n → ℂ) → Chart n → ℂ
  | _, .coeff a, f => fun y ↦ a y * f y
  | _, .dir i, f => diff [i] f
  | _, .lower _ P, f => P.act f
  | _, .plus P Q, f => fun y ↦ P.act f y + Q.act f y
  | _, .comp P Q, f => P.act (Q.act f)
  | _, .total P, f => fun y ↦ ∑ i,(P i).act f y

def principal : {m : ℕ} → Op n m → Chart n → Chart n → ℂ
  | _, .coeff a, y, _ => a y
  | _, .dir i, _, ξ => ξ i
  | _, .lower _ _, _, _ => 0
  | _, .plus P Q, y, ξ => P.principal y ξ + Q.principal y ξ
  | _, .comp P Q, y, ξ => P.principal y ξ * Q.principal y ξ
  | _, .total P, y, ξ => ∑ i,(P i).principal y ξ

def Smooth (U : Set (Chart n)) : {m : ℕ} → Op n m → Prop
  | _, .coeff a => ContDiffOn ℝ ∞ a U
  | _, .dir _ => True
  | _, .lower _ P => P.Smooth U
  | _, .plus P Q => P.Smooth U ∧ Q.Smooth U
  | _, .comp P Q => P.Smooth U ∧ Q.Smooth U
  | _, .total P => ∀ i,(P i).Smooth U

variable {P : Op n m} {f g : Chart n → ℂ}

theorem smooth (hU : IsOpen U) (h : P.Smooth U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (P.act f) U := by
  induction P generalizing f with
  | coeff a => exact ContDiffOn.mul h hf
  | dir i => exact diff_smooth hU hf [i]
  | lower _ _ ih => exact ih h hf
  | plus _ _ ih il => exact (ih h.1 hf).add (il h.2 hf)
  | comp _ _ ih il => exact ih h.1 (il h.2 hf)
  | total _ ih => exact ContDiffOn.sum fun i _ ↦ ih i (h i) hf

theorem locality (hU : IsOpen U) (P : Op n m) (h : EqOn f g U) :
    EqOn (P.act f) (P.act g) U := by
  induction P generalizing f g with
  | coeff a => exact fun _ hx ↦ congrArg (a _ * ·) (h hx)
  | dir i => exact diff_congr hU h [i]
  | lower _ _ ih => exact ih h
  | plus _ _ ih il => exact fun _ hx ↦ congrArg₂ (· + ·) (ih h hx) (il h hx)
  | comp _ _ ih il => exact ih (il h)
  | total _ ih => exact fun _ hx ↦ Finset.sum_congr rfl fun i _ ↦ ih i h hx

theorem act_zero (P : Op n m) : P.act 0 = 0 := by
  induction P with
  | coeff a => funext y; simp [act]
  | dir i => funext y; simp [act,diff_cons,diff_nil]
  | lower _ _ ih => exact ih
  | plus _ _ ih il => funext y; simp [act,ih,il]
  | comp _ _ ih il => rw [act,il,ih]
  | total _ ih => funext y; simp [act,ih]

theorem support (P : Op n m) (f : Chart n → ℂ) : tsupport (P.act f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro y hy
  by_contra hn
  apply hy
  have ht : EqOn f 0 (tsupport f)ᶜ := fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx
  exact (locality (isClosed_tsupport _).isOpen_compl P ht hn).trans (congrFun (P.act_zero) y)

end Op

end ANNS.Hodge
