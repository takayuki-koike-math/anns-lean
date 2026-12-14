module

public import ANNS.ChapterI.EllipticCommutator

/-! # Differentiated leading term for one matrix entry

Both differentiating a coefficient and commuting a cutoff cost one order.
The argument is valid for every output word, including the empty word.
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

theorem diff_commute (hU : IsOpen U) {f : Chart n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (w z : List (Fin n)) : EqOn (diff w (diff z f)) (diff z (diff w f)) U := by
  rw [← diff_append,← diff_append]
  exact word_perm hU hf ((List.perm_append_comm (l₁ := w) (l₂ := z)).map _)

theorem diff_sum {ι : Type*} (hU : IsOpen U) (s : Finset ι) {f : ι → Chart n → ℂ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) (w : List (Fin n)) :
    EqOn (diff w (fun x ↦ ∑ i ∈ s, f i x)) (fun x ↦ ∑ i ∈ s,diff w (f i) x) U := by
  induction w with
  | nil => exact fun _ _ ↦ rfl
  | cons i w ih =>
    intro x hx
    have h (a : ι) := ((diff_smooth hU (hf a) w) x hx).contDiffAt (hU.mem_nhds hx)
    simp only [diff_cons]
    rw [(ih.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq,
      fderiv_fun_sum (fun a _ ↦ (h a).differentiableAt (by simp)),sum_apply]

theorem leading_term (hU : IsOpen U) (hs : K ⊆ U) (hK : IsCompact K)
    {a c : Chart n → ℂ} (ha : ContDiffOn ℝ ∞ a U) (hc : ContDiffOn ℝ ∞ c U)
    (w z : List (Fin n)) (hf : NullJets U K l F) (hl : w.length + z.length ≤ l+1) :
    Vanishes K (fun t x ↦ diff w (fun y ↦ c y * (a y * diff z (F t) y)) x -
      a x * diff z (diff w (fun y ↦ c y * F t y)) x) := by
  have h₁ := commutator_vanishes (F := fun t ↦ diff z (F t)) hU hs hK
    (hc.mul ha) w (fun d hd ↦ hf.derivative hU z (by omega))
  have h₂ := (hf.commutator hU hs hK hc (z++w) (k := 0)
    (by rw [List.length_append]; omega)).value.mul hK (ha.continuousOn.mono hs)
  refine (h₁.sub h₂).congr ?_
  intro t x hx
  have he : EqOn (fun y ↦ c y * a y * diff z (F t) y)
      (fun y ↦ c y * (a y * diff z (F t) y)) U := fun _ _ ↦ mul_assoc _ _ _
  simp only [diff_append]
  rw [diff_congr hU he w (hs hx),diff_commute hU (hf.smooth t) w z (hs hx)]
  ring

theorem filtered_term {m : ℕ} (hU : IsOpen U) (hs : K ⊆ U) (hK : IsCompact K)
    {a c : Chart n → ℂ} (ha : ContDiffOn ℝ ∞ a U) (hc : ContDiffOn ℝ ∞ c U)
    (w : List (Fin n)) (z : JetIndex n m) (hf : NullJets U K l F)
    (hl : w.length + m ≤ l+1) :
    Vanishes K (fun t x ↦
      diff w (fun y ↦ c y * (a y * diff (canonicalWord z.2) (F t) y)) x -
      (if z.1 = Fin.last m then a x * diff (canonicalWord z.2)
        (diff w (fun y ↦ c y * F t y)) x else 0)) := by
  by_cases h : z.1 = Fin.last m
  · simp only [ite_eq_left h]
    exact leading_term hU hs hK ha hc w _ hf
      (by rw [canonicalWord_length,h]; exact hl)
  · simp only [ite_eq_right h,sub_zero]
    have hz : z.1.val < m := by
      have hne : z.1.val ≠ m := fun e ↦ h (Fin.ext e)
      have := z.1.isLt
      omega
    have h₁ := hf.derivative hU (canonicalWord z.2) (l := w.length)
      (by rw [canonicalWord_length]; omega)
    exact ((h₁.mul hU hs hK ha).mul hU hs hK hc).small w le_rfl

end ANNS.EllipticLocal
