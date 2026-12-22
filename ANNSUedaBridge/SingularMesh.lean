module

public import ANNSUedaBridge.SingularPeriodic

/-! # ANNS III.3.11. The mesh intervals touching the finite periodic set. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace SingularAngle
open CircleDeg1Lift
variable {a b t x y r δ ε : ℝ} {F H : CircleDeg1Lift} {p : ℤ} {q m i n : ℕ}

def node (m i : ℕ) : ℝ := i / (m:ℝ)

theorem node_zero (m : ℕ) : node m 0 = 0 := by simp [node]
theorem node_last (h : 0 < m) : node m m = 1 := div_self (by positivity)
theorem node_mono (m : ℕ) : Monotone (node m) := by
  intro i j hij
  unfold node
  gcongr

theorem node_length (m i : ℕ) : node m (i+1) - node m i = 1/(m:ℝ) := by
  rw [node,node,Nat.cast_add,Nat.cast_one,← sub_div,add_sub_cancel_left]

theorem node_mem (h : 0 < m) (hi : i ≤ m) : node m i ∈ Icc (0:ℝ) 1 :=
  ⟨(node_zero m).symm.le.trans (node_mono _ (Nat.zero_le i)),
   (node_mono _ hi).trans (node_last h).le⟩

def touched (m : ℕ) (z : Finset ℝ) : Finset ℕ :=
  (z.image fun x : ℝ => ⌊x*m⌋₊) ∪ (z.image fun x : ℝ => ⌊x*m⌋₊-1)

theorem touched_card (m : ℕ) (z : Finset ℝ) : (touched m z).card ≤ 2*z.card := by
  unfold touched
  exact (Finset.card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add Finset.card_image_le Finset.card_image_le)

theorem touched_mem {z : Finset ℝ} (hm : 0 < m) (hx : x ∈ z)
    (hi : x ∈ Icc (node m i) (node m (i+1))) : i ∈ touched m z := by
  have a := (div_le_iff₀ (by positivity : (0:ℝ)<m)).mp hi.1
  have b := (le_div_iff₀ (by positivity : (0:ℝ)<m)).mp hi.2
  have l : i ≤ ⌊x*m⌋₊ := Nat.le_floor a
  have u : ⌊x*m⌋₊ ≤ i+1 := Nat.floor_le_of_le b
  rcases eq_or_lt_of_le l with d|d
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hx,d.symm⟩)
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,by omega⟩)

theorem fine (h : 0 < δ) (z : Finset ℝ) :
    ∃ m : ℕ, 0 < m ∧ ((touched m z).card:ℝ) / m < δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((2*z.card:ℝ)/δ)
  have v : (0:ℝ) < m := lt_of_le_of_lt (by positivity) hm
  refine ⟨m,by exact_mod_cast v,(div_lt_iff₀ v).mpr ?_⟩
  rw [mul_comm δ]
  exact lt_of_le_of_lt (by exact_mod_cast touched_card m z) ((div_lt_iff₀ h).mp hm)

end SingularAngle
end
end ANNS.ChapterIII.Dynamics
