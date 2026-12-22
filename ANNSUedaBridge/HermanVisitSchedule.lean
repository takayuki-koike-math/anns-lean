module

public import ANNSUedaBridge.HermanVisitRoom

/-! # ANNS III.3.11. A simultaneous width schedule, with infinitely many insertion levels. -/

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
open Brjuno Renormalization
variable {θ x y z D C A B R r s t u v w L : ℝ} {m n k i j N : ℕ}
/-- All widths are chosen before fixing the depth of a finite construction. -/
structure Schedule (θ D R : ℝ) (w : ℕ → ℝ) : Prop where
  irr : Irrational θ
  first : R ≤ w 0
  step : ∀ n, Room D (alpha θ n)⁻¹ (w n) (w (n+1))
  often : ∀ N, ∃ n ≥ N, 1000 * w (n+1) ≤ (alpha θ n)⁻¹

theorem Visits.schedule (v : Visits θ x) (h : Irrational θ) (p : 1 ≤ D)
    (s : 16000*D ≤ x) (l : 2000*R ≤ x) : Schedule θ D R (radius θ x D) := by
  have a := radius_lower h p s 0
  rw [scan] at a
  refine ⟨h,by linarith,room h p s,?_⟩
  intro N
  obtain ⟨n,g,b⟩ := v N
  exact ⟨n,g,low_ratio h p b.le⟩

theorem non_brjuno_schedule (h : Irrational θ) (o : ¬ IsBrjuno θ)
    (p : 1 ≤ D) (R : ℝ) : ∃ w, Schedule θ D R w := by
  let x := max (16000*D) (2000*R)
  exact ⟨_,(not_brjuno_visits h o x).schedule h p (le_max_left _ _) (le_max_right _ _)⟩

theorem non_herman_schedule (h : Irrational θ) (o : ¬ IsHerman θ)
    (p : 1 ≤ D) (R : ℝ) (N : ℕ) :
    ∃ m ≥ N, ∃ w, Schedule (alpha θ m) D R w := by
  let x := max (16000*D) (2000*R)
  have u : 0 ≤ x := (by linarith : 0 ≤ 16000*D).trans (le_max_left _ _)
  obtain ⟨m,l,v⟩ := not_herman_visits h o u N
  exact ⟨m,l,_,v.schedule (irrational h m) p (le_max_left _ _) (le_max_right _ _)⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
