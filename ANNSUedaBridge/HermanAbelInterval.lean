module

public import ANNSUedaBridge.HermanOrbitEstimate

/-! # ANNS III.3.11. Extend a change of coordinate between two adjacent fundamental intervals. -/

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
open CircleKAM CircleDeg1Lift
variable {V W : CircleDeg1Liftˣ} {b c : ℝ → ℝ} {x y t α r : ℝ} {m n : ℤ} {k : ℕ}

/-- A chart in the direction from the standard interval to the
original real line. The endpoint relation is required only as a germ. -/
structure Fundamental (V : CircleDeg1Liftˣ) (b : ℝ → ℝ) : Prop where
  hol : ∀ x ∈ Icc (0:ℝ) 1, AnalyticAt ℝ b x
  regular : ∀ x ∈ Icc (0:ℝ) 1, 0 < deriv b x
  seam : ∀ᶠ x in 𝓝 (0:ℝ), b (x+1) = (V:CircleDeg1Lift) (b x)

def prolong (V : CircleDeg1Liftˣ) (b : ℝ → ℝ) (x : ℝ) :=
  (↑(V^⌊x⌋) : CircleDeg1Lift) (b (Int.fract x))

theorem prolong_integer (V : CircleDeg1Liftˣ) (b : ℝ → ℝ) (x : ℝ) (n : ℤ) :
    prolong V b (x+n) = (↑(V^n):CircleDeg1Lift) (prolong V b x) := by
  rw [prolong,Int.fract_add_intCast,Int.floor_add_intCast,add_comm ⌊x⌋,zpow_add,
    Units.val_mul,CircleDeg1Lift.mul_apply,prolong]

theorem prolong_next (V : CircleDeg1Liftˣ) (b : ℝ → ℝ) (x : ℝ) :
    prolong V b (x+1) = (V:CircleDeg1Lift) (prolong V b x) := by
  simpa only [Int.cast_one,zpow_one] using prolong_integer V b x 1

theorem prolong_start (V : CircleDeg1Liftˣ) (b : ℝ → ℝ) (h : x ∈ Ico (0:ℝ) 1) :
    prolong V b x = b x := by
  rw [prolong,Int.fract_eq_self.mpr h,Int.floor_eq_zero_iff.mpr h,zpow_zero]
  rfl

theorem Fundamental.closed (a : Fundamental V b) (h : x ∈ Icc (0:ℝ) 1) :
    prolong V b x = b x := by
  rcases h.2.eq_or_lt with h₁|h₁
  · rw [h₁,← zero_add 1,prolong_next,prolong_start _ _ (show (0:ℝ) ∈ Ico 0 1 by simp)]
    exact a.seam.self_of_nhds.symm
  exact prolong_start V b ⟨h.1,h₁⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
