module

public import ANNS.ChapterIII.AtlasPluriharmonicAlgebra

/-! # ANNS V.4.8. Scalar coefficients and total normal degree in (366) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.NormalJet

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {n m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
open Finset
variable {U : Opens X} {c d : ℕ → ℕ → X → ℂ} {v : X → ℂ}
namespace Coeff

structure Valid (A : Atlas X) (U : Opens X) (k : ℕ) (c : ℕ → ℕ → X → ℂ) : Prop where
  pluri : ∀ p q, A.PluriharmonicOn (c p q) U
  bound : ∀ p q, k < p + q → c p q = 0

def eval (k : ℕ) (c : ℕ → ℕ → X → ℂ) (x : X) (w : ℂ) : ℂ :=
  ∑ p ∈ range (k+1), ∑ q ∈ range (k+1), c p q x * w^p * (conj w)^q

def constant (v : X → ℂ) (p q : ℕ) : X → ℂ :=
  if p = 0 ∧ q = 0 then v else 0

def shift (c : ℕ → ℕ → X → ℂ) : ℕ → ℕ → X → ℂ
  | 0, _ => 0
  | p+1, q => c p q

def dual (c : ℕ → ℕ → X → ℂ) (p q : ℕ) (x : X) := conj (c q p x)

theorem zero_pluri : A.PluriharmonicOn 0 U :=
  fun x _ => (show A.Good (fun _ => (0:ℂ)) x from analyticAt_const).pluri

theorem valid_constant (h : A.PluriharmonicOn v U) (k : ℕ) :
    Valid A U k (constant v) where
  pluri p q := by
    unfold constant
    split
    · exact h
    · exact zero_pluri
  bound p q e := by
    unfold constant
    split
    · omega
    · rfl

theorem Valid.add (h : Valid A U k c) (g : Valid A U k d) : Valid A U k (c+d) where
  pluri p q x hx := (h.pluri p q x hx).add (g.pluri p q x hx)
  bound p q e := by simp only [Pi.add_apply,h.bound p q e,g.bound p q e,add_zero]

theorem Valid.shift (h : Valid A U k c) : Valid A U (k+1) (Coeff.shift c) where
  pluri p q := by
    cases p with
    | zero => exact zero_pluri
    | succ p => exact h.pluri p q
  bound p q e := by
    cases p with
    | zero => rfl
    | succ p => exact h.bound p q (by omega)

theorem Valid.dual (h : Valid A U k c) : Valid A U k (dual c) where
  pluri p q x hx := (h.pluri q p x hx).conjugate
  bound p q e := by
    funext x
    rw [Coeff.dual,h.bound q p (by omega),Pi.zero_apply,map_zero]

omit [TopologicalSpace X] in
theorem eval_add (k : ℕ) (c d : ℕ → ℕ → X → ℂ) (x : X) (w : ℂ) :
    eval k (c+d) x w = eval k c x w + eval k d x w := by
  simp only [eval,Pi.add_apply,add_mul,Finset.sum_add_distrib]

omit [TopologicalSpace X] in
theorem eval_zero (k : ℕ) (c : ℕ → ℕ → X → ℂ) (x : X) : eval k c x 0 = c 0 0 x := by
  simp [eval,Finset.sum_range_succ']

omit [TopologicalSpace X] in
theorem eval_constant (k : ℕ) (v : X → ℂ) (x : X) (w : ℂ) :
    eval k (constant v) x w = v x := by
  simp [eval,Finset.sum_range_succ',constant]

omit [TopologicalSpace X] in
theorem eval_dual (k : ℕ) (c : ℕ → ℕ → X → ℂ) (x : X) (w : ℂ) :
    eval k (dual c) x w = conj (eval k c x w) := by
  simp only [eval,dual,map_sum,map_mul,map_pow,starRingEnd_self_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem Valid.eval_shift (h : Valid A U k c) (x : X) (w : ℂ) :
    eval (k+1) (Coeff.shift c) x w = w * eval k c x w := by
  unfold eval
  rw [Finset.sum_range_succ',Finset.mul_sum]
  simp only [Coeff.shift,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_range_succ,h.bound p (k+1) (by omega),Pi.zero_apply,zero_mul,zero_mul,
    add_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [pow_succ]
  ring

end Coeff

end ANNS.ChapterIII.NormalJet
