module

public import ANNS.ChapterIII.MarkedThresholdScore

/-! # ANNS III.2.71–72. Comparing incidences containing the exceptional branch with old incidences -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open Set
open scoped Classical
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

set_option maxRecDepth 5400
namespace Threshold
variable {ι : Type} {E : Faces ι} {F : Faces (Option ι)} {u : ι → ℕ}
    {i : ι} {C D : Finset ι} {m n k d N p q : ℕ}
variable {B : Finset (Option ι)}

def replaceBy (i : ι) : Option ι → ι
  | none => i
  | some j => j

theorem replace_inj (h : some i ∉ B) : Set.InjOn (replaceBy i) B := by
  rintro (_|a) ha (_|b) hb e
  · rfl
  · change i = b at e
    exact (h (e.symm ▸ hb)).elim
  · change a = i at e
    exact (h (e ▸ ha)).elim
  exact congrArg some (show a = b from e)

theorem replace_old (h : none ∉ B) :
    (B.image (replaceBy i)).image some = B := by
  ext x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨_|j,hj,rfl⟩ := Finset.mem_image.mp ha
    · exact (h hj).elim
    exact hj
  intro hx
  cases x with
  | none => exact (h hx).elim
  | some j => exact ⟨j,Finset.mem_image.mpr ⟨some j,hx,rfl⟩,rfl⟩

theorem replace_sum (hi : some i ∉ B) (v : divideAt C u m none < u i) :
    (∑ j ∈ B, divideAt C u m j) ≤ ∑ j ∈ B.image (replaceBy i), u j := by
  rw [Finset.sum_image (replace_inj hi)]
  apply Finset.sum_le_sum
  rintro (_|j) _
  · exact v.le
  exact le_rfl

theorem replace_strict (hi : some i ∉ B) (v : divideAt C u m none < u i)
    (h : none ∈ B) :
    priority N m (divideAt C u m) B < priority N m u (B.image (replaceBy i)) := by
  rw [priority,priority,Finset.card_image_of_injOn (replace_inj hi),
    Finset.sum_image (replace_inj hi)]
  apply Nat.add_lt_add_left
  refine Finset.sum_lt_sum ?_ ⟨none,h,v⟩
  rintro (_|j) _
  · exact v.le
  exact le_rfl

theorem replace_weak (c : some i ∉ B) (v : divideAt C u m none < u i) :
    priority N m (divideAt C u m) B ≤ priority N m u (B.image (replaceBy i)) := by
  rw [priority,priority,Finset.card_image_of_injOn (replace_inj c)]
  exact Nat.add_le_add_left (replace_sum c v) _

end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
