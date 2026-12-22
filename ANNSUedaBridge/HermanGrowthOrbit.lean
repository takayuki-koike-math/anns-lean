module

public import ANNSUedaBridge.HermanGrowthMargin

/-! # ANNS III.3.11. The first comparison at any chosen Gauss tail. -/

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
namespace Herman
open Brjuno Renormalization CircleKAM
variable {θ C L x y r s t u v A B D : ℝ} {n m i j k : ℕ} {w : ℕ → ℝ}

theorem width_dominates_height (h : Irrational θ) (a : Allowance C A D)
    (s : 4*D ≤ w m)
    (g : ∀ n ≥ m, Growth C (cost θ n) (w n) (w (n+1))) (k : ℕ) :
    A * height (alpha θ m) k + excess θ D (m+k) ≤ w (m+k) := by
  induction k with
  | zero =>
    rw [height,mul_zero,zero_add,Nat.add_zero]
    exact (excess_le a.positive.2.2.le _ _).trans s
  | succ k ih =>
    rw [step h,← Nat.add_assoc]
    have l : 0 ≤ height (alpha θ m) k :=
      (Nat.cast_nonneg k).trans (height_ge (irrational h m) k)
    exact (g _ (Nat.le_add_right _ _)).step a h l ih

/-- Starting arbitrarily far out, the Herman condition forces
a width at least M times one plus the entire remaining Gauss sum. -/
theorem width_overtakes (h : IsHerman θ)
    (l : Tendsto w atTop atTop) (p : 1 ≤ C)
    (g : ∀ᶠ n in atTop, Growth C (cost θ n) (w n) (w (n+1)))
    (M : ℝ) (N : ℕ) :
    ∃ n ≥ N, M * (1 + phi (alpha θ n)) ≤ w n := by
  let A := max (2*C) M
  have a : 2*C ≤ A := le_max_left _ _
  obtain ⟨D,d⟩ := allowance p a
  obtain ⟨u,gu⟩ := eventually_atTop.1 g
  obtain ⟨m,sm,bm⟩ := ((l.eventually (eventually_ge_atTop (4*D))).and
    (eventually_ge_atTop (max u N))).exists
  obtain ⟨k,b⟩ := h.2.2 m
  have j := width_dominates_height h.1 d sm
    (fun _ t => gu _ ((le_max_left _ _).trans (bm.trans t))) k
  refine ⟨m+k,(le_max_right u N).trans (bm.trans (Nat.le_add_right _ _)),?_⟩
  apply le_trans _ j
  have q := phi_nonneg (irrational h.1 (m+k))
  have y : M ≤ A := le_max_right _ _
  have z := mul_le_mul_of_nonneg_left b (zero_le_one.trans d.positive.2.1)
  linarith only [mul_le_mul_of_nonneg_right y q,z,y,d.err,p,a,
    excess_ge h.1 d.positive.2.2.le (m+k)]

end Herman
end
end ANNS.ChapterIII.Dynamics
