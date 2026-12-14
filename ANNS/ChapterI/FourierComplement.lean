module

public import ANNS.ChapterI.FourierProjection

/-! # ANNS I.6.7 — a closed complex Banach subspace without a topological complement
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology
open scoped ENNReal

namespace ANNS.Uncomplemented
open Module

abbrev Pair (k : ℕ) := Block (k+1) × Block (k+1)

/-- The ℓ∞-sum of the finite-dimensional blocks. -/
abbrev Ambient := ↥(lp Pair ∞)

/-- The coordinatewise graph of the normalized Fourier transforms. -/
def graphs : Submodule ℂ Ambient where
  carrier := {x | ∀ k : ℕ, (x k).2 = transform (k+1) (x k).1}
  zero_mem' := by intro k; change 0 = transform (k+1) 0; rw [map_zero]
  add_mem' := by
    intro x y hx hy k
    change (x k).2 + (y k).2 = transform (k+1) ((x k).1 + (y k).1)
    rw [map_add,hx k,hy k]
  smul_mem' := by
    intro a x hx k
    change a • (x k).2 = transform (k+1) (a • (x k).1)
    rw [map_smul,hx k]

theorem graphs_closed : IsClosed (graphs : Set Ambient) := by
  change IsClosed {x : Ambient | ∀ k : ℕ, (x k).2 = transform (k+1) (x k).1}
  rw [ofPred_forall]
  apply isClosed_iInter
  intro k
  have hc : Continuous (fun x : Ambient ↦ x k) := (lp.evalCLM ℂ Pair ∞ k).continuous
  exact isClosed_eq hc.snd ((transform (k+1)).toLinearMap.continuous_of_finiteDimensional.comp hc.fst)

theorem single_mem (k : ℕ) (x : Block (k+1)) :
    lp.single (E := Pair) ∞ k (x,transform (k+1) x) ∈ graphs := by
  intro j
  rw [lp.single_apply]
  by_cases h : j = k
  · subst j
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h]
    exact (map_zero (transform (j+1))).symm

theorem no_retraction (P : Ambient →L[ℂ] graphs)
    (hi : ∀ x : graphs, P x = x) : False := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((2 * ‖P‖)^2)
  let J := lp.singleContinuousLinearMap ℂ Pair ∞ k
  let Q := ((lp.evalCLM ℂ Pair ∞ k).comp (graphs.subtypeL.comp (P.comp J))).toLinearMap
  have hg (z : Pair k) : (Q z).2 = transform (k+1) (Q z).1 :=
    (P (J z)).property k
  have hv (x : Block (k+1)) : Q (x,transform (k+1) x) = (x,transform (k+1) x) := by
    let z : graphs := ⟨_,single_mem k x⟩
    change (P z.val).val k = _
    rw [hi z]
    exact lp.single_apply_self _ _ _
  have hp (z : Pair k) : ‖Q z‖ ≤ ‖P‖ * ‖z‖ := by
    refine (lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) (P (J z)).val k).trans ?_
    have he : ‖J z‖ = ‖z‖ := lp.norm_single (by simp) k z
    exact (P.le_opNorm (J z)).trans (by rw [he])
  have h := projection_bound Q hg hv (norm_nonneg P) hp
  rw [Real.sqrt_le_iff] at h
  push_cast at h
  linarith [h.2]

/-- A concrete counterexample for the last assertion of Remark I.6.7.
No continuous-complement theorem is assumed from [Wh]. -/
theorem no_topological_complement (B : Submodule ℂ Ambient) : ¬ graphs.IsTopCompl B := by
  intro h
  exact no_retraction ⟨_,h.continuous_projectionOnto⟩
    (fun x ↦ Submodule.projectionOnto_apply_left h.isCompl x)

theorem closed_uncomplemented : ∃ A : Submodule ℂ Ambient,
    IsClosed (A : Set Ambient) ∧ ∀ B, ¬ A.IsTopCompl B :=
  ⟨graphs,graphs_closed,no_topological_complement⟩

/-- ANNS I.6.7 in existential form. -/
theorem banach_example : ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℂ V)
    (_ : CompleteSpace V) (A : Submodule ℂ V), IsClosed (A : Set V) ∧
      ∀ B : Submodule ℂ V, ¬ A.IsTopCompl B :=
  ⟨Ambient,inferInstance,inferInstance,inferInstance,closed_uncomplemented⟩

end ANNS.Uncomplemented
