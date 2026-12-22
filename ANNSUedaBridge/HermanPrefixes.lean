module

public import ANNSUedaBridge.HermanCondition

/-! # ANNS III.3.11. Realizing infinite sequences of positive continued-fraction entries by compactness. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Brjuno Renormalization
variable {θ x y z r t A B C L : ℝ} {m n i j k : ℕ}
variable {a : ℕ → ℕ} {u : ℕ → ℝ}

def windows (a : ℕ → ℕ) (n : ℕ) : Set (ℕ → ℝ) :=
  Icc 0 1 ∩ ⋂ i, ⋂ (_ : i < n), {u | u i * ((a i:ℝ) + u (i+1)) = 1}

theorem window_iff : u ∈ windows a n ↔ (∀ i, 0 ≤ u i) ∧ (∀ i, u i ≤ 1) ∧
    ∀ i < n, u i * ((a i:ℝ) + u (i+1)) = 1 := by
  simp only [windows,mem_inter_iff,mem_Icc,Pi.le_def,Pi.zero_apply,Pi.one_apply,
    mem_iInter,mem_ofPred_eq,and_assoc]

theorem windows_closed (a : ℕ → ℕ) (n : ℕ) : IsClosed (windows a n) :=
  isClosed_Icc.inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply i).mul (continuous_const.add (continuous_apply (i+1))))
      continuous_const)

theorem finite_windows (p : ∀ i, 1 ≤ a i) (n : ℕ) : (windows a n).Nonempty := by
  induction n generalizing a with
  | zero =>
    exact ⟨0,window_iff.mpr ⟨fun _ => le_rfl,fun _ => zero_le_one,fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih (a := fun i => a (i+1)) (fun _ => p _)
    obtain ⟨v,w,b⟩ := window_iff.mp hu
    have h : 1 ≤ (a 0:ℝ) + u 0 :=
      le_add_of_le_of_nonneg (by exact_mod_cast p 0) (v _)
    let z : ℕ → ℝ := fun i => Nat.casesOn i ((a 0:ℝ)+u 0)⁻¹ u
    refine ⟨z,window_iff.mpr ⟨?_,?_,?_⟩⟩
    · rintro (_|i)
      · exact inv_nonneg.mpr (zero_le_one.trans h)
      · exact v i
    · rintro (_|i)
      · exact inv_le_one_of_one_le₀ h
      · exact w i
    · rintro (_|i) hi
      · exact inv_mul_cancel₀ (zero_lt_one.trans_le h).ne'
      · exact b i (Nat.lt_of_succ_lt_succ hi)

theorem infinite_windows (p : ∀ i, 1 ≤ a i) :
    ∃ u : ℕ → ℝ, (∀ i, 0 ≤ u i) ∧ ∀ i, u i * ((a i:ℝ) + u (i+1)) = 1 := by
  have h (i : ℕ) : windows a (i+1) ⊆ windows a i := by
    intro u hu
    obtain ⟨v,w,b⟩ := window_iff.mp hu
    exact window_iff.mpr ⟨v,w,fun j hj => b j (Nat.lt_succ_of_lt hj)⟩
  have c : IsCompact (windows a 0) :=
    isCompact_Icc.of_isClosed_subset (windows_closed _ _) inter_subset_left
  obtain ⟨u,b⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    _ h (finite_windows p) c (windows_closed a)
  exact ⟨u,(window_iff.mp (mem_iInter.mp b 0)).1,fun i =>
    (window_iff.mp (mem_iInter.mp b (i+1))).2.2 i (Nat.lt_succ_self _)⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
