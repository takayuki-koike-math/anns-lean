module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Path
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Tactic

/-! # The overlapping subdivision in ANNS Mini-Exercise I.7.30(i)

The first and last charts are prescribed. Each intermediate chart contains
two successive subintervals. The proof follows the Appendix's Lebesgue-number
argument and uses an explicit uniform mesh.
-/

@[expose] public section
noncomputable section
open Set Metric unitInterval

namespace ANNS.PathSubdivision

def grid (M : ℕ) (hM : 0 < M) (k : ℕ) : I :=
  ⟨(min k M : ℕ) / (M : ℝ),by positivity,
    (div_le_one (by exact_mod_cast hM : (0 : ℝ) < M)).mpr (by exact_mod_cast min_le_right k M)⟩

theorem grid_zero (M : ℕ) (hM : 0 < M) : grid M hM 0 = 0 := by
  apply Subtype.ext
  simp [grid]

theorem grid_last (M : ℕ) (hM : 0 < M) : grid M hM M = 1 := by
  apply Subtype.ext
  simp [grid,show (M : ℝ) ≠ 0 by exact_mod_cast hM.ne']

theorem grid_strict (M : ℕ) (hM : 0 < M) {k : ℕ} (hk : k < M) :
    grid M hM k < grid M hM (k+1) := by
  change (min k M : ℕ) / (M : ℝ) < (min (k+1) M : ℕ) / (M : ℝ)
  rw [min_eq_left hk.le,min_eq_left hk]
  exact (div_lt_div_iff_of_pos_right (by exact_mod_cast hM : (0 : ℝ) < M)).mpr
    (by exact_mod_cast Nat.lt_succ_self k)

theorem grid_two_dist (M : ℕ) (hM : 0 < M) (k : ℕ) {s : I}
    (hs : s ∈ Icc (grid M hM k) (grid M hM (k+2))) :
    dist s (grid M hM k) ≤ 2 / (M : ℝ) := by
  change |(s : ℝ) - (min k M : ℕ) / (M : ℝ)| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr
    (show (min k M : ℕ) / (M : ℝ) ≤ (s : ℝ) from hs.1))]
  have hmin : ((min (k+2) M : ℕ) : ℝ) ≤ (min k M : ℕ) + 2 := by
    exact_mod_cast (show min (k+2) M ≤ min k M + 2 by omega)
  have hu : (s : ℝ) ≤ (min (k+2) M : ℕ) / (M : ℝ) := hs.2
  calc
    (s : ℝ) - (min k M : ℕ) / (M : ℝ) ≤
      (min (k+2) M : ℕ) / (M : ℝ) - (min k M : ℕ) / (M : ℝ) := sub_le_sub_right hu _
    _ ≤ 2 / (M : ℝ) := by
      rw [← sub_div]
      apply (div_le_div_iff_of_pos_right (by exact_mod_cast hM : (0 : ℝ) < M)).mpr
      linarith

theorem grid_last_dist (M : ℕ) (hM : 0 < M) {s : I}
    (hs : s ∈ Icc (grid M hM (M-1)) 1) :
    dist s 1 ≤ 2 / (M : ℝ) := by
  change |(s : ℝ) - 1| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ 1 from hs.2))]
  have hm : ((M-1 : ℕ) : ℝ) + 1 = M := by exact_mod_cast Nat.sub_add_cancel hM
  have hl : ((M-1 : ℕ) : ℝ) / (M : ℝ) ≤ s := by
    have hval : (min (M-1) M : ℕ) / (M : ℝ) ≤ (s : ℝ) := hs.1
    simpa only [min_eq_left (Nat.sub_le M 1)] using hval
  have hd : (M : ℝ) > 0 := by exact_mod_cast hM
  have he : ((M-1 : ℕ) : ℝ) / (M : ℝ) + 1 / (M : ℝ) = 1 := by
    rw [← add_div,hm,div_self hd.ne']
  calc
    -((s : ℝ)-1) ≤ 1 / (M : ℝ) := by linarith
    _ ≤ 2 / (M : ℝ) := div_le_div_of_nonneg_right (by norm_num) hd.le

/-- A compact interval cover with the same prescribed chart at both ends. -/
theorem interval_subdivision {ι : Type*} (U : ι → Set I)
    (hU : ∀ i,IsOpen (U i)) (hc : ∀ s,∃ i,s ∈ U i)
    (j₀ : ι) (h₀ : (0 : I) ∈ U j₀) (h₁ : (1 : I) ∈ U j₀) :
    ∃ (N : ℕ) (t : ℕ → I) (j : ℕ → ι),
      0 < N ∧ t 0 = 0 ∧ t (N+1) = 1 ∧
      (∀ k ≤ N,t k < t (k+1)) ∧ j 0 = j₀ ∧ j N = j₀ ∧
      (∀ k < N,Icc (t k) (t (k+2)) ⊆ U (j k)) ∧
      Icc (t N) (t (N+1)) ⊆ U (j N) := by
  classical
  obtain ⟨r,hr,hrU⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU
    (show univ ⊆ ⋃ i,U i from fun s _ ↦ mem_iUnion.mpr (hc s))
  obtain ⟨r₀,hr₀,hs₀⟩ := Metric.isOpen_iff.mp (hU j₀) 0 h₀
  obtain ⟨r₁,hr₁,hs₁⟩ := Metric.isOpen_iff.mp (hU j₀) 1 h₁
  let ε := min r (min r₀ r₁)
  have hε : 0 < ε := lt_min hr (lt_min hr₀ hr₁)
  obtain ⟨M,hMbig⟩ := exists_nat_gt (max (2/ε) (2 : ℝ))
  have hMtwo : (2 : ℝ) < M := (le_max_right _ _).trans_lt hMbig
  have hM : 0 < M := by exact_mod_cast (show (0 : ℝ) < M by linarith)
  have hM2 : 2 < M := by exact_mod_cast hMtwo
  have hmesh : 2 / (M : ℝ) < ε := by
    apply (div_lt_iff₀ (by exact_mod_cast hM : (0 : ℝ) < M)).mpr
    have h := (div_lt_iff₀ hε).mp ((le_max_left _ _).trans_lt hMbig)
    nlinarith
  choose pick hpick using fun s : I ↦ hrU s (mem_univ s)
  let j : ℕ → ι := fun k ↦ if k=0 ∨ k=M-1 then j₀ else pick (grid M hM k)
  refine ⟨M-1,grid M hM,j,by omega,grid_zero _ _,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Nat.sub_add_cancel hM] using grid_last M hM
  · intro k hk
    exact grid_strict M hM (by omega)
  · simp [j]
  · simp [j]
  · intro k hk s hs
    have hd : dist s (grid M hM k) < ε := (grid_two_dist M hM k hs).trans_lt hmesh
    by_cases hk0 : k=0
    · subst k
      simp only [j,ite_true,true_or,eq_self]
      apply hs₀
      rw [mem_ball]
      simpa only [grid_zero] using hd.trans_le ((min_le_right r _).trans (min_le_left r₀ r₁))
    · have hkN : k ≠ M-1 := by omega
      simp only [j,hk0,hkN,false_or,ite_false]
      exact hpick _ (hd.trans_le (min_le_left r _))
  · intro s hs
    have hs' : s ∈ Icc (grid M hM (M-1)) 1 := by
      simpa only [Nat.sub_add_cancel hM,grid_last] using hs
    simp only [j,or_true,ite_true]
    exact hs₁ ((grid_last_dist M hM hs').trans_lt
      (hmesh.trans_le ((min_le_right r _).trans (min_le_right r₀ r₁))))

/-- Exactly the overlap and endpoint-chart requirements in Mini-Exercise I.7.30(i). -/
theorem loop_subdivision {X ι : Type*} [TopologicalSpace X] {x : X}
    (U : ι → Set X) (hU : ∀ i,IsOpen (U i)) (hc : ∀ x,∃ i,x ∈ U i)
    (j₀ : ι) (hx : x ∈ U j₀) (γ : Path x x) :
    ∃ (N : ℕ) (t : ℕ → I) (j : ℕ → ι),
      0 < N ∧ t 0 = 0 ∧ t (N+1) = 1 ∧
      (∀ k ≤ N,t k < t (k+1)) ∧ j 0 = j₀ ∧ j N = j₀ ∧
      (∀ k < N,MapsTo γ (Icc (t k) (t (k+2))) (U (j k))) ∧
      MapsTo γ (Icc (t N) (t (N+1))) (U (j N)) := by
  exact interval_subdivision (fun i ↦ γ ⁻¹' U i)
    (fun i ↦ (hU i).preimage γ.continuous) (fun s ↦ hc (γ s)) j₀
    (by simpa using hx) (by simpa using hx)

end ANNS.PathSubdivision
