module

public import ANNS.ChapterI.EllipticExpressionMatrix
public import ANNS.ChapterI.CarlemanBall

/-! # ANNS I.8.65 — separate the three layers of an order-two system

All coefficients refer to the same sorted multi-indices as the intrinsic principal symbol.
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

namespace ANNS.ScalarPrincipal
open SmoothFields SmoothPartials CoordinatePDE EllipticLocal

variable {n r : ℕ} {A : Coefficients n r 2} {x : Chart n} {U : Set (Chart n)}
    {f : Chart n → Fiber r}

def layer (A : Coefficients n r 2) (w : List (Fin n)) (x : Chart n) (p q : Fin r) :=
  ∑ z,if canonicalWord z.2 = w then A z x p q else 0

theorem regroup (w : List (Fin n)) (h : w.length ≤ 2) (g : List (Fin n) → ℂ) (c : ℂ) :
    c * g w = (if w = [] then c else 0) * g [] +
      (∑ i,(if w = [i] then c else 0) * g [i]) +
      ∑ i,∑ j,(if w = [i,j] then c else 0) * g [i,j] := by
  match w with
  | [] => simp
  | [i] => simp [ite_mul]
  | [i,j] => simp [ite_mul,ite_and]
  | _::_::_::_ => simp at h

theorem layer_split (A : Coefficients n r 2) (g : List (Fin n) → ℂ)
    (x : Chart n) (p q : Fin r) :
    ∑ z,A z x p q * g (canonicalWord z.2) = layer A [] x p q * g [] +
      (∑ i,layer A [i] x p q * g [i]) + ∑ i,∑ j,layer A [i,j] x p q * g [i,j] := by
  have he (z : JetIndex n 2) : (canonicalWord z.2).length ≤ 2 := by
    rw [canonicalWord_length]; exact Nat.le_of_lt_succ z.1.isLt
  simp only [fun z ↦ regroup _ (he z) g (A z x p q),Finset.sum_add_distrib]
  simp only [layer,Finset.sum_mul]
  congr 1
  · congr 1
    exact Finset.sum_comm
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

def topMatrix (A : Coefficients n r 2) (x : Chart n) (p q : Fin r) (i j : Fin n) :=
  (layer A [i,j] x p q + layer A [j,i] x p q) / 2

theorem top_swap (A : Coefficients n r 2) (x : Chart n) (p q : Fin r) (i j : Fin n) :
    topMatrix A x p q i j = topMatrix A x p q j i := by unfold topMatrix; rw [add_comm]

theorem contract (A : Coefficients n r 2) (x : Chart n) (p q : Fin r)
    (g : Fin n → Fin n → ℂ) (hg : ∀ i j,g i j = g j i) :
    ∑ i,∑ j,layer A [i,j] x p q * g i j = ∑ i,∑ j,topMatrix A x p q i j * g i j := by
  have he : ∑ i,∑ j,layer A [j,i] x p q * g i j =
      ∑ i,∑ j,layer A [i,j] x p q * g i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hg i j]
  simp only [topMatrix,div_mul_eq_mul_div,add_mul,Finset.sum_add_distrib,← Finset.sum_div,he]
  ring

end ANNS.ScalarPrincipal
