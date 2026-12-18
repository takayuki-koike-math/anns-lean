module

public import Oka.HilbertSamuelSeries
public import Oka.HilbertSamuelGenerators

/-! Inclusion and exclusion for finitely many translated cones, valid at every truncation order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {d r n k : ℕ}
variable {D E : Set (Term d r)} {t u : Term d r}
variable {b c a g : ℕ → ℕ} {p q : Polynomial ℤ}

theorem cone_series (t : Term d r) : Generates d (Polynomial.X ^ deg t) (count (cone t)) := by
  intro n
  rw [expansion_monomial]
  split_ifs with h
  · rw [cone_count t h,show n+d-deg t = n-deg t+d by omega]
  have e : terms (cone t) n = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro u k
    exact h ((Finset.sum_le_sum (fun j _ => k.1.2 j)).trans k.2)
  rw [count,e,Set.ncard_empty,Nat.cast_zero]

theorem empty_series (d r : ℕ) : HasSeries d (count (∅ : Set (Term d r))) := by
  refine ⟨0,fun n => ?_⟩
  rw [zero_series d n,count,terms,empty_inter,Set.ncard_empty]

theorem union_series (h : HasSeries d (count D)) (t : HasSeries d (count E))
    (k : HasSeries d (count (D ∩ E))) : HasSeries d (count (D ∪ E)) := by
  apply h.inclusion t k
  intro n
  have e : terms (D ∩ E) n = terms D n ∩ terms E n := by
    ext
    simp only [terms,mem_inter_iff]
    tauto
  simp only [count,e,show terms (D ∪ E) n = terms D n ∪ terms E n from
    Set.union_inter_distrib_right _ _ _]
  exact Set.ncard_union_add_ncard_inter _ _ (terms_finite _ _) (terms_finite _ _)

theorem cones_series {F : Set (Term d r)} (l : F.Finite) :
    HasSeries d (count (cones F)) ∧ ∀ t, HasSeries d (count (cones F ∩ cone t)) := by
  induction F, l using Set.Finite.induction_on with
  | empty =>
    simp only [cones_empty,empty_inter]
    exact ⟨empty_series _ _,fun _ => empty_series _ _⟩
  | @insert t F _ _ ih =>
    rw [cones_insert,union_comm]
    refine ⟨union_series ih.1 ⟨_,cone_series _⟩ (ih.2 t),fun u => ?_⟩
    rw [union_inter_distrib_right]
    rcases cone_inter t u with e|⟨v,e⟩
    · rw [e,union_empty]
      exact ih.2 u
    have a : (cones F ∩ cone u) ∩ (cone t ∩ cone u) = cones F ∩ cone v := by
      rw [← e]
      ext
      simp only [mem_inter_iff]
      tauto
    refine union_series (ih.2 u) ?_ ?_
    · rw [e]
      exact ⟨_,cone_series _⟩
    rw [a]
    exact ih.2 v
end Oka.Grauert.HilbertSamuel
