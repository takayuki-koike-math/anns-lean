module

public import ANNS.ChapterIII.PolydiscIntegral

/-! # ANNS III.1, p.363. The sharp anisotropic Cauchy estimate (120) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Polydisc

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {f g : H n → ℂ} {x : H n}

variable {c z : H n} {R : Fin n → ℝ} {D : Set (H n)} {a : Fin n → ℕ}

variable {C : ℝ}

theorem mixed_estimate (hf : AnalyticOnNhd ℂ f (closedBox c R)) (hr : ∀ i, 0 < R i)
    (hb : ∀ w ∈ closedBox c R, ‖f w‖ ≤ C) (a : Fin n → ℕ) {l : List (Fin n)}
    (h : l.Nodup) (hz : z ∈ closedBox c R) (hi : ∀ i ∈ l, z i = c i) :
    ‖mixedD a l f z‖ ≤ (∏ i ∈ l.toFinset, ((a i).factorial:ℝ) / R i ^ a i) * C := by
  induction l generalizing z with
  | nil => simpa [mixedD] using hb z hz
  | cons i l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp h
    have hm : AnalyticOnNhd ℂ (mixedD a l f) (closedBox c R) :=
      fun y hy ↦ mixedD_analytic (hf _ hy) _ _
    have he := hi i List.mem_cons_self
    have hd : AnalyticAt ℂ (mixedD a l f) (slot z i (z i)) := by
      rw [slot_self];exact hm z hz
    let M := (∏ j ∈ l.toFinset, ((a j).factorial:ℝ) / R j ^ a j) * C
    have hv (w : ℂ) (hw : w ∈ sphere (c i) (R i)) : ‖(mixedD a l f ∘ slot z i) w‖ ≤ M := by
      refine ih hl (slot_box hz (sphere_subset_closedBall hw)) ?_
      intro j hj
      rw [slot_ne _ (show j ≠ i by rintro rfl;exact hn hj)]
      exact hi j (List.mem_cons_of_mem i hj)
    have H := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (a i) (hr i)
      ((slice_closed hm hz i).diffContOnCl_ball (Set.Subset.refl _)) hv
    have h₁ := iterated_slot hd (a i)
    rw [slot_self,he] at h₁
    rw [h₁] at H
    rw [mixedD,List.toFinset_cons,Finset.prod_insert (by simpa)]
    refine H.trans_eq ?_
    unfold M
    ring

theorem cauchy_estimate (hf : AnalyticOnNhd ℂ f (closedBox c R)) (hr : ∀ i, 0 < R i)
    (hb : ∀ w ∈ closedBox c R, ‖f w‖ ≤ C) (a : Fin n → ℕ) :
    ‖multiD a f c‖ ≤ ((∏ i, ((a i).factorial:ℝ)) / ∏ i, R i ^ a i) * C := by
  have hz : c ∈ closedBox c R := fun i ↦ mem_closedBall_self (hr i).le
  have h := mixed_estimate hf hr hb a (List.nodup_finRange n) hz (fun _ _ ↦ rfl)
  have he : (List.finRange n).toFinset = Finset.univ := by ext; simp
  rw [he,Finset.prod_div_distrib] at h
  exact h

theorem compact_box (c : H n) (R : Fin n → ℝ) : IsCompact (closedBox c R) :=
  by
    have he : closedBox c R = univ.pi (fun i ↦ closedBall (c i) (R i)) := by
      ext; simp [closedBox,Set.mem_pi]
    rw [he]
    exact isCompact_univ_pi fun i ↦ isCompact_closedBall (c i) (R i)

theorem formula_120 (hf : AnalyticOnNhd ℂ f (closedBox c R)) (hr : ∀ i, 0 < R i)
    (a : Fin n → ℕ) :
    ‖multiD a f c‖ ≤ ((∏ i, ((a i).factorial:ℝ)) / ∏ i, R i ^ a i) *
      ⨆ w : ↥(closedBox c R), ‖f w‖ := by
  apply cauchy_estimate hf hr
  have h := (compact_box c R).bddAbove_image hf.continuousOn.norm
  have h' : BddAbove (Set.range (fun w : ↥(closedBox c R) ↦ ‖f w‖)) := by
    exact h.mono (by rintro _ ⟨w,rfl⟩;exact ⟨w.val,w.property,rfl⟩)
  exact fun w hw ↦ le_ciSup h' ⟨w,hw⟩

end ANNS.ChapterIII.Polydisc
