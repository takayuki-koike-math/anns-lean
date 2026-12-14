module

public import ANNS.ChapterI.ContinuationLayers

/-! # The two lower order matrix layers define continuous real-linear couplings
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

def SmoothOn (A : Coefficients n r 2) (U : Set (Chart n)) :=
  ∀ z p q,ContDiffOn ℝ ∞ (fun y ↦ A z y p q) U

theorem layer_smooth (h : SmoothOn A U) (w : List (Fin n)) (p q : Fin r) :
    ContDiffOn ℝ ∞ (fun y ↦ layer A w y p q) U := by
  unfold layer
  refine ContDiffOn.sum fun z _ ↦ ?_
  by_cases he : canonicalWord z.2 = w
  · simpa [he] using h z p q
  · simp [he]; exact contDiffOn_const

def entry (p q : Fin r) : Fiber r →L[ℝ] Fiber r :=
  (ContinuousLinearMap.single ℝ (fun _ : Fin r ↦ ℂ) p).comp (ContinuousLinearMap.proj q)

theorem entry_apply (p q j : Fin r) (v : Fiber r) :
    entry p q v j = if j = p then v q else 0 := by
  change (Pi.single p (v q) : Fiber r) j = _
  rw [Pi.single_apply]

def lower (A : Coefficients n r 2) (x : Chart n) : Fiber r →L[ℝ] Fiber r :=
  -(∑ q,∑ p,layer A [] x p q • entry p q)

def jetEntry (i : Fin n) (p q : Fin r) : (Chart n →L[ℝ] Fiber r) →L[ℝ] Fiber r :=
  (entry p q).comp (ContinuousLinearMap.apply ℝ (Fiber r) (Pi.basisFun ℝ (Fin n) i))

def middle (A : Coefficients n r 2) (x : Chart n) : (Chart n →L[ℝ] Fiber r) →L[ℝ] Fiber r :=
  -(∑ q,∑ i : Fin n,∑ p,layer A [i] x p q •
    (entry p q).comp (ContinuousLinearMap.apply ℝ (Fiber r) (Pi.basisFun ℝ (Fin n) i)))

theorem lower_apply (A : Coefficients n r 2) (x : Chart n) (v : Fiber r) (p : Fin r) :
    lower A x v p = -(∑ q,layer A [] x p q * v q) := by
  simp [lower,sum_apply,Finset.sum_apply,entry_apply,mul_ite]

theorem middle_apply (A : Coefficients n r 2) (x : Chart n) (v : Chart n →L[ℝ] Fiber r)
    (p : Fin r) :
    middle A x v p = -(∑ q,∑ i,layer A [i] x p q * v (Pi.basisFun ℝ (Fin n) i) q) := by
  simp [middle,sum_apply,Finset.sum_apply,entry_apply,mul_ite]

theorem lower_continuous (h : SmoothOn A U) : ContinuousOn (lower A) U := by
  unfold lower
  exact (continuousOn_finsetSum _ fun q _ ↦ continuousOn_finsetSum _ fun p _ ↦
    (layer_smooth h [] p q).continuousOn.smul continuousOn_const).neg

theorem weighted {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (v : Fin n → Fin r → Fin r → V) (h : SmoothOn A U) :
    ContinuousOn (fun x ↦ -(∑ q,∑ i,∑ p,layer A [i] x p q • v i p q)) U := by
  exact (continuousOn_finsetSum _ fun q _ ↦ continuousOn_finsetSum _ fun i _ ↦
    continuousOn_finsetSum _ fun p _ ↦ (layer_smooth h [i] p q).continuousOn.smul
      (continuousOn_const (c := v i p q))).neg

theorem middle_continuous (h : SmoothOn A U) : ContinuousOn (middle A) U := by
  exact weighted jetEntry h

end ANNS.ScalarPrincipal
