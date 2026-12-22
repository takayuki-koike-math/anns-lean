module

public import ANNSUedaBridge.HermanStripInverse

/-! # ANNS III.3.11. At rational translation number the whole map has finite order modulo the period. -/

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
open CircleKAM CircleDeg1Lift Complex
variable {θ r R s t x y : ℝ} {V L : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
  {z w : ℂ} {n m : ℕ}
variable {f : ℝ → ℝ} {U : CircleDeg1Lift}

theorem MeanLimit.strict (a : MeanLimit U f) : StrictMono f := by
  intro x y h
  refine (a.monotone h.le).lt_of_ne ?_
  intro e
  obtain ⟨z,u,v⟩ := exists_between h
  have q : f =ᶠ[𝓝 z] (fun _ => f x) := by
    filter_upwards [Ioo_mem_nhds u v] with w hw
    exact le_antisymm ((a.monotone hw.2.le).trans_eq e.symm) (a.monotone hw.1.le)
  have j := a.smooth.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ (mem_univ z) q
  have b : f (x+1) = f x := j (mem_univ (x+1))
  rw [a.period] at b
  linarith

theorem MeanLimit.power (a : MeanLimit U f) (n : ℕ) (x : ℝ) :
    f ((U^n) x) = f x + n * U.translationNumber := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply,a.factor,ih,Nat.cast_succ]
    ring

theorem MeanLimit.periodic (a : MeanLimit U f) {m : ℤ}
    (t : (n:ℝ) * U.translationNumber = m) (x : ℝ) : (U^n) x = x + m := by
  apply a.strict.injective
  rw [a.power,t]
  exact (a.lift.map_add_int x m).symm

theorem MeanLimit.rational (a : MeanLimit U f) {q : ℚ}
    (h : U.translationNumber = (q:ℝ)) (x : ℝ) : (U^q.den) x = x + q.num := by
  apply a.periodic
  rw [h,Rat.cast_def,mul_div_cancel₀ _ (by exact_mod_cast q.den_ne_zero)]

end Herman
end
end ANNS.ChapterIII.Dynamics
