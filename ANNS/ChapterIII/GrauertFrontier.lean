module

public import ANNS.ChapterIII.GrauertNonStein

/-! # ANNS III.2.190. The two boundary components and their coincidence at full width -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1720000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GrauertTorus

open ComplexTangent ComplexGeometry Set Filter Function ANNS
open scoped Topology ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
variable {θ a b c : ℝ}
variable {x : T}

def cross (x : T) (t : ℝ) : T := ![(t : Circle),x 1,x 2,x 3]

theorem cross_continuous (x : T) : Continuous (cross x) := by
  have h : Continuous ((↑) : ℝ → Circle) := (AddCircle.isCoveringMap_coe (1:ℝ)).continuous
  apply continuous_pi
  intro i
  fin_cases i
  · exact h
  all_goals exact continuous_const

theorem cross_level (h : x ∈ level c) : cross x c = x := by
  ext i
  fin_cases i
  · exact Eq.symm h
  all_goals rfl

theorem level_closure (p : a < b) (j : c ∈ Icc a b) :
    level c ⊆ closure (band a b : Set T) := by
  intro x hx
  rw [← closure_Ioo p.ne] at j
  have e := mem_closure_image (cross_continuous x).continuousAt j
  rw [cross_level hx] at e
  refine closure_mono ?_ e
  rintro _ ⟨t,h,rfl⟩
  exact ⟨t,h,rfl⟩

theorem band_closure (p : a < b) :
    closure (band a b : Set T) = {x : T | x 0 ∈ ((↑) : ℝ → Circle) '' Icc a b} := by
  have h : Continuous ((↑) : ℝ → Circle) := (AddCircle.isCoveringMap_coe (1:ℝ)).continuous
  apply Subset.antisymm
  · apply closure_minimal _ ((isCompact_Icc.image h).isClosed.preimage (continuous_apply 0))
    rintro _ ⟨t,i,rfl'⟩
    exact ⟨t,⟨i.1.le,i.2.le⟩,rfl'⟩
  rintro x ⟨t,i,e⟩
  exact level_closure p i (show x ∈ level t from e.symm)

theorem misses_right (j : b ≤ a+1) : Disjoint (band a b : Set T) (level b) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨s,h,k⟩ l
  have v : b ∈ Ico s (s+1) := ⟨h.2.le,by linarith [h.1]⟩
  have u : s ∈ Ico s (s+1) := by simp
  exact h.2.ne (AddCircle.injOn_coe_Ico 1 s u v (k.trans l))

theorem levels_disjoint (p : a < b) (j : b < a+1) : Disjoint (level a) (level b) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact p.ne (AddCircle.injOn_coe_Ico 1 a (by simp) ⟨p.le,j⟩ ((Eq.symm hx).trans hy))

theorem band_frontier (p : a < b) (j : b ≤ a+1) :
    frontier (band a b : Set T) = level a ∪ level b := by
  rw [frontier,(band a b).isOpen.interior_eq]
  apply Subset.antisymm
  · rintro x ⟨k,t⟩
    rw [band_closure p] at k
    obtain ⟨c,⟨l,r⟩,e⟩ := k
    rcases l.eq_or_lt with u|u
    · exact Or.inl (u.symm ▸ (show x ∈ level c from e.symm))
    rcases r.eq_or_lt with v|v
    · exact Or.inr (v ▸ (show x ∈ level c from e.symm))
    exact (t ⟨c,⟨u,v⟩,e⟩).elim
  rintro x (hx|hx)
  · exact ⟨level_closure p (left_mem_Icc.mpr p.le) hx,fun k =>
      Set.disjoint_left.mp (misses_left j) k hx⟩
  · exact ⟨level_closure p (right_mem_Icc.mpr p.le) hx,fun k =>
      Set.disjoint_left.mp (misses_right j) k hx⟩

theorem middle_frontier : frontier (band 0 1 : Set T) = level 0 := by
  have r : level 1 = level 0 := by
    have h : ((1:ℝ) : Circle) = ((0:ℝ) : Circle) := by simp
    unfold level
    rw [h]
  rw [band_frontier zero_lt_one (by norm_num),r,union_self]

end ANNS.ChapterIII.GrauertTorus

