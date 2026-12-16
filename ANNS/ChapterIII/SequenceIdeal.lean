module

public import ANNS.ChapterIII.PlaneVanishing
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # ANNS III.1.38(i). A compact sequence of simple zeros -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Vanishing
open Filter Set
open scoped Topology
open Oka.AnalyticSheaf Holomorphic Coherence
open Oka (HolGerm germAt)
variable {Ω : Opens ℂ} {p : Ω} {S : Set ℂ}

/-- Natural index k represents the positive integer k+1 in the text. -/
def reciprocal (k : ℕ) : ℂ := ↑(1 / ((k : ℝ) + 1))
def sequenceSet : Set ℂ := insert 0 (range reciprocal)

theorem sequenceSet_eq : sequenceSet = {0} ∪ {z : ℂ | ∃ n : ℕ, 0 < n ∧ z = 1 / (n : ℂ)} := by
  ext z
  change (z = 0 ∨ ∃ k, reciprocal k = z) ↔ z = 0 ∨ _
  apply or_congr_right
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k+1,Nat.succ_pos _,by simp [reciprocal]⟩
  · rintro ⟨_ | k,hk,rfl⟩
    · exact (lt_irrefl _ hk).elim
    · exact ⟨k,by simp [reciprocal]⟩

theorem reciprocal_re_pos (k : ℕ) : 0 < (reciprocal k).re := by
  simp only [reciprocal,Complex.ofReal_re]
  positivity

theorem reciprocal_ne_zero (k : ℕ) : reciprocal k ≠ 0 :=
  fun h ↦ (ne_of_gt (reciprocal_re_pos k)) (congrArg Complex.re h)

theorem reciprocal_injective : Function.Injective reciprocal := by
  intro k l h
  simp only [reciprocal,Complex.ofReal_inj,one_div,inv_inj,add_left_inj,Nat.cast_inj] at h
  exact h

theorem reciprocal_tendsto : Tendsto reciprocal atTop (𝓝 0) := by
  unfold reciprocal
  simpa only [Function.comp_def, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem sequenceSet_closed : IsClosed sequenceSet :=
  reciprocal_tendsto.isCompact_insert_range.isClosed

theorem sequence_cluster : ∃ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ sequenceSet :=
  mem_closure_ne_iff_frequently_within.mp (mem_closure_of_tendsto reciprocal_tendsto
    (Eventually.of_forall fun k ↦ ⟨Or.inr ⟨k,rfl⟩,reciprocal_ne_zero k⟩))

theorem sequence_exterior : (0 : ℂ) ∈ closure sequenceSetᶜ := by
  have h : Tendsto (fun k ↦ -reciprocal k) atTop (𝓝 0) := by
    simpa only [neg_zero] using reciprocal_tendsto.neg
  refine mem_closure_of_tendsto h (Eventually.of_forall fun k ↦ ?_)
  have hn : (-reciprocal k).re < 0 := by rw [Complex.neg_re];exact neg_neg_of_pos (reciprocal_re_pos k)
  rintro (e | ⟨l,e⟩)
  · rw [e,Complex.zero_re] at hn
    exact (lt_irrefl _ hn)
  · rw [← e] at hn
    exact (not_lt.mpr (reciprocal_re_pos l).le) hn

theorem sequence_isolated (k : ℕ) :
    ∀ᶠ z in 𝓝 (reciprocal k), z ∈ sequenceSet → z = reciprocal k := by
  let v : ℕ → ℂ := fun j ↦ if j = k then 0 else reciprocal j
  have hv : Tendsto v atTop (𝓝 0) := by
    apply reciprocal_tendsto.congr'
    filter_upwards [eventually_gt_atTop k] with j hj
    simp only [v,ite_eq_right (ne_of_gt hj)]
  have hm : reciprocal k ∈ (insert 0 (range v))ᶜ := by
    rintro (e | ⟨j,e⟩)
    · exact reciprocal_ne_zero k e
    · by_cases hj : j = k
      · rw [show v j = 0 by simp [v,hj]] at e
        exact reciprocal_ne_zero k e.symm
      · exact hj (reciprocal_injective ((show reciprocal j = v j from
          (ite_eq_right hj).symm).trans e))
  filter_upwards [hv.isCompact_insert_range.isClosed.isOpen_compl.mem_nhds hm] with z hz
  rintro (e | ⟨j,rfl⟩)
  · exact (hz (Or.inl e)).elim
  · by_cases hj : j = k
    · rw [hj]
    · exact (hz (Or.inr ⟨j,ite_eq_right hj⟩)).elim

theorem sequence_zero : idealAt sequenceSet (pt 0) = ⊥ :=
  idealAt_cluster sequence_cluster

theorem sequence_simple (k : ℕ) :
    idealAt sequenceSet (pt (reciprocal k)) = Ideal.span {parameter (reciprocal k)} :=
  idealAt_isolated (Or.inr ⟨k,rfl⟩) (sequence_isolated k)

theorem sequence_outside {z : ℂ} (hz : z ∉ sequenceSet) :
    idealAt sequenceSet (pt z) = ⊤ :=
  idealAt_outside (sequenceSet_closed.isOpen_compl.eventually_mem hz)

theorem sequence_not_finite : ¬ FiniteAt (vanish plane sequenceSet) (pt 0) :=
  not_finiteAt sequenceSet_closed sequence_zero sequence_exterior

theorem sequence_entire_zero (s : Sec (vanish plane sequenceSet) ⊤) : s = 0 :=
  entire_zero sequence_cluster s

end ANNS.ChapterIII.Vanishing

namespace ANNS.ChapterIII
open Vanishing Coherence

theorem example_1_38_i : ¬ Coherent (vanish plane sequenceSet) :=
  fun h ↦ sequence_not_finite (h.1 (pt 0))

end ANNS.ChapterIII
