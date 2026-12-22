module

public import ANNSUedaBridge.HermanLevelsTendsto

/-! # ANNS III.3.11. Shortest positively oriented return intervals. -/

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
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
theorem min_turn (f : ℝ → ℝ) (h : Periodic f 1) (u : Continuous f) :
    ∃ x, ∀ y, f x ≤ f y := by
  obtain ⟨x,_,p⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1))
    u.continuousOn
  refine ⟨x,fun y => ?_⟩
  have t : f x ≤ f (Int.fract y) := p (show Int.fract y ∈ Icc (0:ℝ) 1 from
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩)
  have k : Periodic f (⌊y⌋:ℝ) := by simpa using h.zsmul ⌊y⌋
  rw [Int.fract,k.sub_eq] at t
  exact t

structure Shortest (V H : CircleDeg1Liftˣ) (θ : ℝ) (n : ℕ) (x M : ℝ) : Prop where
  arc : Circuit V H θ
  positive : 0 < signedError θ n
  least : ∀ y, offsetAt (lap V θ n) x ≤ offsetAt (lap V θ n) y
  short : ∀ y, offsetAt (lap V θ n) y ≤ M

theorem Circuit.shortest (c : Circuit V H θ) (u : 0 < M) :
    ∀ᶠ k in atTop, ∃ x, Shortest V H θ (2*k) x M := by
  have t : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => (show k ≤ 2*k by omega)) tendsto_id
  filter_upwards [t.eventually (c.small u)] with k l
  obtain ⟨x,h⟩ := min_turn _ (offset_period (lap V θ (2*k))) (offset_cont _)
  exact ⟨x,c,signed_positive c.irr k,h,fun y => (le_abs_self _).trans (l y).le⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
