module

public import ANNS.ChapterI.EllipticNullJets

/-! # Local algebra of negligible jets under smooth multipliers

At each derivative the coefficient and the section each contribute one
term. Compactness bounds the coefficient without a global extension.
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
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev

variable {n : ℕ} {K U : Set (Chart n)} {F G : ℕ → Chart n → ℂ}
variable {k l : ℕ}

variable (hU : IsOpen U) (hs : K ⊆ U)

theorem derivative_add {f g : Chart n → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (i : Fin n) (x : Chart n) (hx : x ∈ U) (ho : IsOpen U) :
    diff [i] (fun y ↦ f y + g y) x = diff [i] f x + diff [i] g x := by
  change fderiv ℝ (f+g) x (Pi.basisFun ℝ (Fin n) i) = _
  rw [fderiv_add ((hf x hx).contDiffAt (ho.mem_nhds hx) |>.differentiableAt (by simp))
    ((hg x hx).contDiffAt (ho.mem_nhds hx) |>.differentiableAt (by simp))]
  rfl

include hU hs in
theorem NullJets.add (hf : NullJets U K k F) (hg : NullJets U K k G) :
    NullJets U K k (fun t y ↦ F t y + G t y) := by
  induction k generalizing F G with
  | zero => exact of_zero (fun t ↦ (hf.smooth t).add (hg.smooth t)) (hf.value.add hg.value)
  | succ k ih =>
    refine of_succ (fun t ↦ (hf.smooth t).add (hg.smooth t)) (hf.value.add hg.value) ?_
    intro i
    exact (ih (hf.step hU i) (hg.step hU i)).congr hU hs fun t x hx ↦
      (derivative_add (hf.smooth t) (hg.smooth t) i x hx hU).symm

include hU hs in
theorem NullJets.sub (hf : NullJets U K k F) (hg : NullJets U K k G) :
    NullJets U K k (fun t y ↦ F t y - G t y) := by
  induction k generalizing F G with
  | zero => exact of_zero (fun t ↦ (hf.smooth t).sub (hg.smooth t)) (hf.value.sub hg.value)
  | succ k ih =>
    refine of_succ (fun t ↦ (hf.smooth t).sub (hg.smooth t)) (hf.value.sub hg.value) ?_
    intro i
    refine (ih (hf.step hU i) (hg.step hU i)).congr hU hs ?_
    intro t x hx
    change _ = fderiv ℝ (F t-G t) x (Pi.basisFun ℝ (Fin n) i)
    rw [fderiv_sub (((hf.smooth t) x hx).contDiffAt (hU.mem_nhds hx) |>.differentiableAt (by simp))
      (((hg.smooth t) x hx).contDiffAt (hU.mem_nhds hx) |>.differentiableAt (by simp))]
    rfl

theorem NullJets.zero (U K : Set (Chart n)) (k : ℕ) :
    NullJets U K k (fun _ _ ↦ 0) := by
  induction k with
  | zero => exact of_zero (fun _ ↦ contDiffOn_const) (Vanishes.zero _)
  | succ k ih =>
    apply of_succ (fun _ ↦ contDiffOn_const) (Vanishes.zero _)
    intro i
    simpa [diff_cons,diff_nil] using ih

include hU hs in
theorem NullJets.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → Chart n → ℂ}
    (h : ∀ i, NullJets U K k (f i)) :
    NullJets U K k (fun t y ↦ ∑ i ∈ s,f i t y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using NullJets.zero U K k
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i).add hU hs ih

include hU in
theorem derivative_mul {f g : Chart n → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (i : Fin n) (x : Chart n) (hx : x ∈ U) :
    diff [i] (fun y ↦ f y * g y) x = diff [i] f x * g x + f x * diff [i] g x := by
  change fderiv ℝ (f*g) x (Pi.basisFun ℝ (Fin n) i) = _
  rw [fderiv_mul ((hf x hx).contDiffAt (hU.mem_nhds hx) |>.differentiableAt (by simp))
    ((hg x hx).contDiffAt (hU.mem_nhds hx) |>.differentiableAt (by simp))]
  simp only [add_apply,smul_apply,smul_eq_mul,diff_cons,diff_nil]
  ring

include hU hs in
theorem NullJets.mul (hf : NullJets U K k F) (hK : IsCompact K)
    {c : Chart n → ℂ} (hc : ContDiffOn ℝ ∞ c U) :
    NullJets U K k (fun t y ↦ c y * F t y) := by
  induction k generalizing F c with
  | zero =>
    exact of_zero (fun t ↦ hc.mul (hf.smooth t))
      (hf.value.mul hK (hc.continuousOn.mono hs))
  | succ k ih =>
    refine of_succ (fun t ↦ hc.mul (hf.smooth t))
      (hf.value.mul hK (hc.continuousOn.mono hs)) ?_
    intro i
    have h₁ := ih (hf.lower (Nat.le_succ k)) (diff_smooth hU hc [i])
    have h₂ := ih (hf.step hU i) hc
    exact (h₁.add hU hs h₂).congr hU hs fun t x hx ↦
      (derivative_mul hU hc (hf.smooth t) i x hx).symm

end ANNS.EllipticLocal
