module

public import ANNSUedaBridge.SingularConcentration

/-! # ANNS III.3.11. Reading a mesh subfamily with mathlib's absolute continuity filter. -/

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

def segments (g : ℝ → ℝ) (m : ℕ) (s : Finset ℕ) : ℕ × (ℕ → ℝ × ℝ) :=
  (m, fun i => (g (node m i), if i ∈ s then g (node m (i+1)) else g (node m i)))

open AbsolutelyContinuousOnInterval
variable {g k : ℝ → ℝ} {s : Finset ℕ}

theorem admissible (hg : Monotone g) (hm : 0 < m) (s : Finset ℕ) :
    segments g m s ∈ disjWithin (g 0) (g 1) := by
  have u : Monotone (fun i => g (node m i)) := hg.comp (node_mono m)
  have k (i : ℕ) : g (node m i) ≤ ((segments g m s).2 i).2 := by
    simp only [segments]
    split
    · exact u (Nat.le_succ _)
    · exact le_rfl
  have l (i : ℕ) : ((segments g m s).2 i).2 ≤ g (node m (i+1)) := by
    simp only [segments]
    split
    · exact le_rfl
    · exact u (Nat.le_succ _)
  constructor
  · intro i hi
    have w : i < m := Finset.mem_range.mp hi
    rw [uIcc_of_le (hg zero_le_one)]
    have p := hg (node_mem hm w.le).1
    have q := hg (node_mem hm w).2
    exact ⟨⟨p,(k i).trans ((l i).trans q)⟩,p.trans (k i),(l i).trans q⟩
  intro i _ j _ hij
  change Disjoint (uIoc (g (node m i)) _) (uIoc (g (node m j)) _)
  rw [uIoc_of_le (k i),uIoc_of_le (k j)]
  rcases lt_or_gt_of_ne hij with h|h
  · exact Ioc_disjoint_Ioc_of_le ((l i).trans (u h))
  exact (Ioc_disjoint_Ioc_of_le ((l j).trans (u h))).symm

theorem read_segments (hg : Monotone g) (hk : Monotone k) (hs : s ⊆ Finset.range m) :
    ∑ i ∈ Finset.range m, dist (k ((segments g m s).2 i).1) (k ((segments g m s).2 i).2)
      = mass (k ∘ g) m s := by
  have h : Finset.range m ∩ s = s := Finset.inter_eq_right.mpr hs
  unfold mass
  rw [← h,← Finset.sum_ite_mem,h]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · have l := hk (hg (node_mono m (Nat.le_succ i)))
    simp only [segments,hi,ite_true,comp_apply]
    rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr l)]
  simp [segments,hi]

theorem ac_bound (hg : Monotone g) (hk : Monotone k)
    (h : AbsolutelyContinuousOnInterval k (g 0) (g 1)) (he : 0 < ε) :
    ∃ δ > 0, ∀ m : ℕ, 0 < m → ∀ s ⊆ Finset.range m,
      mass g m s < δ → mass (k ∘ g) m s < ε := by
  obtain ⟨δ,hd,hδ⟩ := (absolutelyContinuousOnInterval_iff _ _ _).mp h ε he
  refine ⟨δ,hd,fun m hm s hs ht => ?_⟩
  rw [← read_segments hg hk hs]
  apply hδ (segments g m s) (admissible hg hm s)
  exact (read_segments hg monotone_id hs).trans_lt ht

end SingularAngle
end
end ANNS.ChapterIII.Dynamics
