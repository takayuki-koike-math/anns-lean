module

public import ANNS.ChapterIII.MonomialPairSupport

/-! # ANNS III.2.71–72. Principalization strategy for any finite family, with all centers in the support -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1020000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

open Set
open scoped Classical
set_option maxRecDepth 5000
variable {ι σ : Type} {E : Faces ι} {u v : ι → ℕ} {i j : ι}
variable {F : Faces (Option ι)} {C : Finset ι} {k l : ι} {N : ℕ}

variable {w : σ → ι → ℕ} {c : ι → ℕ}

theorem pivot_of_empty [Finite σ] (h : mixed E w = ∅) : ∃ c, Pivot E w c := by
  let _ := Fintype.ofFinite σ
  let c (i : ι) := if Common w i then ∑ a, w a i else 0
  refine ⟨c,fun i hi => ?_,fun s hs => ?_⟩
  · by_contra hn
    simp [c,hn] at hi
  have hn : ¬ Hit w {i | i ∈ s ∧ ¬ Common w i} := by
    intro hp
    have hm : {i | i ∈ s ∧ ¬ Common w i} ∈ mixed E w :=
      ⟨hp,fun _ hi => hi.2,s,hs,fun _ hi => hi.1⟩
    rw [h] at hm
    exact hm
  unfold Hit at hn
  push Not at hn
  obtain ⟨a,ha⟩ := hn
  refine ⟨a,fun i hi => ?_⟩
  by_cases hc : Common w i
  · simp only [c,hc,↓reduceIte]
    exact Finset.single_le_sum (f := fun b => w b i) (fun b _ => Nat.zero_le _)
      (Finset.mem_univ a)
  have hz := ha i ⟨hi,hc⟩
  omega

theorem plan_by_count [Finite σ] [Nonempty σ] (n : ℕ) :
    ∀ {ι : Type} [Finite ι] {E : Faces ι} {w : σ → ι → ℕ},
      (mixed E w).ncard = n → Plan E w := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ E w he
    rcases Set.eq_empty_or_nonempty (mixed E w) with h|⟨s,hs⟩
    · obtain ⟨c,hc⟩ := pivot_of_empty h
      exact hc.plan
    let C := s.toFinite.toFinset
    have h : (C : Set ι) ∈ mixed E w := by simpa [C] using hs
    apply Plan.step C (mixed_two h) h.1
    intro F hf
    exact ih _ (by rw [← he]; exact mixed_drop h hf) rfl

/-- No stratum outside the common zero set is used, even when an
individual pair of terms would require comparison there. -/
theorem finite_plan [Finite ι] [Finite σ] [Nonempty σ] (E : Faces ι) (w : σ → ι → ℕ) :
    Plan E w :=
  plan_by_count (mixed E w).ncard rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
