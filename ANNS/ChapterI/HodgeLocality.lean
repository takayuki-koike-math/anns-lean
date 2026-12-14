module

public import ANNS.ChapterI.HodgeOperators

/-! # Complex linearity, locality and smoothness on compact tests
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


theorem smooth_of_support (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hs : tsupport f ⊆ U) : ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases h : y ∈ U
  · exact hf.contDiffAt (hU.mem_nhds h)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp
      (fun h' ↦ h (hs h')))

theorem smooth_test (hU : IsOpen U) (h : P.Smooth U) (hf : ContDiffOn ℝ ∞ f U)
    (hs : tsupport f ⊆ U) : ContDiff ℝ ∞ (P.act f) :=
  smooth_of_support hU (smooth hU h hf) ((P.support _).trans hs)

theorem compact (P : Op n m) (hf : HasCompactSupport f) : HasCompactSupport (P.act f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (P.support _)

theorem act_add (hU : IsOpen U) (h : P.Smooth U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    EqOn (P.act (fun y ↦ f y + g y)) (fun y ↦ P.act f y + P.act g y) U := by
  induction P generalizing f g with
  | coeff a => exact fun _ _ ↦ mul_add _ _ _
  | dir i => exact fun y hy ↦ derivative_add hf hg i y hy hU
  | lower _ _ ih => exact ih h hf hg
  | plus _ _ ih il =>
    intro y hy
    simp only [act,ih h.1 hf hg hy,il h.2 hf hg hy]
    ring
  | comp P Q ih il =>
    exact (locality hU P (il h.2 hf hg)).trans
      (ih h.1 (smooth hU h.2 hf) (smooth hU h.2 hg))
  | total _ ih =>
    intro y hy
    simp only [act,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ ih i (h i) hf hg hy

theorem act_smul (hU : IsOpen U) (h : P.Smooth U) (hf : ContDiffOn ℝ ∞ f U) (c : ℂ) :
    EqOn (P.act (fun y ↦ c * f y)) (fun y ↦ c * P.act f y) U := by
  induction P generalizing f with
  | coeff a => exact fun _ _ ↦ mul_left_comm _ _ _
  | dir i =>
    intro y hy
    change fderiv ℝ (c • f) y _ = _
    rw [fderiv_const_smul ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))]
    rfl
  | lower _ _ ih => exact ih h hf
  | plus _ _ ih il =>
    intro y hy
    simp only [act,ih h.1 hf hy,il h.2 hf hy,mul_add]
  | comp P Q ih il =>
    exact (locality hU P (il h.2 hf)).trans (ih h.1 (smooth hU h.2 hf))
  | total _ ih =>
    intro y hy
    simp only [act,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ ih i (h i) hf hy

theorem act_sum {ι : Type*} (hU : IsOpen U) (h : P.Smooth U)
    {F : ι → Chart n → ℂ} (hf : ∀ i,ContDiffOn ℝ ∞ (F i) U) (s : Finset ι) :
    EqOn (P.act (fun y ↦ ∑ i ∈ s,F i y)) (fun y ↦ ∑ i ∈ s,P.act (F i) y) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro y _
    simp only [Finset.sum_empty]
    exact congrFun P.act_zero y
  | @insert i s hi ih =>
    intro y hy
    simp only [Finset.sum_insert hi]
    exact (act_add hU h (hf i) (ContDiffOn.sum (s := s) (fun j _ ↦ hf j)) hy).trans
      (congrArg (_ + ·) (ih hy))

end Op

end ANNS.Hodge
