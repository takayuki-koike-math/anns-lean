module

public import ANNSUedaBridge.HermanLogGrowth

/-! # ANNS III.3.11. The repeated-square itinerary satisfies Herman's condition. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Brjuno Renormalization
variable {θ x y z r t A B C L : ℝ} {m n i j k : ℕ}
variable {a : ℕ → ℕ} {u : ℕ → ℝ}
open ANNS.ChapterI
variable {v : ℕ → ℝ}

theorem Entries.sq_upper (e : Entries θ squareEntries) (n : ℕ) :
    phi (alpha θ n) ≤ 2*power n := by
  have t := e.sq_tempered.all_bounds e.irr (by norm_num) n
  linarith [(e.cost_sq n).2,power_large n]

theorem Entries.sq_herman (e : Entries θ squareEntries) : IsHerman θ := by
  refine ⟨e.irr,e.sq_tempered.brjuno e.irr,?_⟩
  intro m
  by_contra! h
  let x := fun i : ℕ => height (alpha θ m) (100+i)
  let y := fun i : ℕ => 2*power (m+(100+i))
  have l (i : ℕ) : 100 ≤ x i := by
    exact le_trans (by push_cast;linarith : (100:ℝ) ≤ ((100+i:ℕ):ℝ))
      (height_ge (irrational e.irr m) _)
  have v (i : ℕ) : 3*Real.log (x i) ≤ Real.log (x (i+1)) := by
    have t := (h (100+i)).le.trans (e.sq_tempered.all_bounds e.irr (by norm_num) _)
    rw [show x (i+1) = action (cost θ (m+(100+i))) (x i) from step e.irr m (100+i)]
    exact growth_of_below (l i) (by norm_num at t; exact t)
  have w (i : ℕ) : Real.log (y (i+1)) ≤ 2*Real.log (y i) := power_log (m+(100+i))
  obtain ⟨i,t⟩ := growth_compare (u := fun i => Real.log (x i)) (v := fun i => Real.log (y i))
    (Real.log_pos (by linarith [l 0])) v w
  have a : x i ≤ y i := (h (100+i)).le.trans (e.sq_upper _)
  exact t.not_ge (Real.log_le_log (by linarith [l i]) a)

end Herman
end
end ANNS.ChapterIII.Dynamics
