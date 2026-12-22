module

public import ANNSUedaBridge.HermanAbelRegular

/-! # ANNS III.3.11. Every orbit runs to the two ends when the translation number is positive. -/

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

theorem orbit_above (p : 0 < (V:CircleDeg1Lift).translationNumber) (x y : ℝ) :
    ∃ n : ℤ, y ≤ (↑(V^n):CircleDeg1Lift) x := by
  obtain ⟨m,l⟩ := exists_int_gt (y-x)
  obtain ⟨n,t⟩ := exists_int_gt ((m:ℝ)/(V:CircleDeg1Lift).translationNumber)
  have q : (m:ℝ) < (↑(V^n):CircleDeg1Lift).translationNumber := by
    rw [translationNumber_zpow]
    exact (div_lt_iff₀ p).mp t
  exact ⟨n,le_trans (by linarith) (lt_map_of_int_lt_translationNumber _ q x).le⟩

theorem orbit_below (p : 0 < (V:CircleDeg1Lift).translationNumber) (x y : ℝ) :
    ∃ n : ℤ, (↑(V^n):CircleDeg1Lift) x ≤ y := by
  obtain ⟨m,l⟩ := exists_int_lt (y-x)
  obtain ⟨n,t⟩ := exists_int_lt ((m:ℝ)/(V:CircleDeg1Lift).translationNumber)
  have q : (↑(V^n):CircleDeg1Lift).translationNumber < m := by
    rw [translationNumber_zpow]
    exact (lt_div_iff₀ p).mp t
  exact ⟨n,le_trans (map_lt_of_translationNumber_lt_int _ q x).le (by linarith)⟩

theorem Fundamental.onto (a : Fundamental V b) (u : SmoothPair V)
    (p : 0 < (V:CircleDeg1Lift).translationNumber) : Surjective (prolong V b) := by
  have c : Continuous (prolong V b) := continuous_iff_continuousAt.mpr fun x =>
    (a.smooth u x).continuousAt
  apply c.surjective
  · apply tendsto_atTop_atTop_of_monotone (a.increases u).monotone
    intro y
    obtain ⟨n,h⟩ := orbit_above p (prolong V b 0) y
    exact ⟨0+n,by rwa [prolong_integer]⟩
  apply tendsto_atBot_atBot_of_monotone (a.increases u).monotone
  intro y
  obtain ⟨n,h⟩ := orbit_below p (prolong V b 0) y
  exact ⟨0+n,by rwa [prolong_integer]⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
