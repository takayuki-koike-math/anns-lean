module

public import ANNSUedaBridge.HermanStripFactor

/-! # ANNS III.3.11. Critical points of an analytic degree-one lift form a finite set in a period. -/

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

def MeanLimit.lift (a : MeanLimit U f) : CircleDeg1Lift := ⟨⟨f,a.monotone⟩,a.period⟩

theorem MeanLimit.integer (a : MeanLimit U f) (x : ℝ) (i : ℤ) :
    f (x-i) = f x - i := a.lift.map_sub_int x i

theorem MeanLimit.deriv_fract (a : MeanLimit U f) (x : ℝ) :
    deriv f (Int.fract x) = deriv f x := by
  rw [Int.fract,← deriv_comp_sub_const,
    show (fun t : ℝ => f (t-⌊x⌋)) = fun t => f t - ⌊x⌋ from funext fun t => a.integer t _,
    deriv_sub_const]

theorem MeanLimit.diff (a : MeanLimit U f) : Differentiable ℝ f :=
  fun x => (a.smooth x (mem_univ _)).differentiableAt

theorem MeanLimit.critical (a : MeanLimit U f) :
    {x ∈ Icc (0:ℝ) 1 | deriv f x = 0}.Finite := by
  by_contra inf
  obtain ⟨x,_,h⟩ := (show {x ∈ Icc (0:ℝ) 1 | deriv f x = 0}.Infinite from inf
    ).exists_accPt_of_subset_isCompact isCompact_Icc (fun _ p => p.1)
  have q : ∃ᶠ y in 𝓝[≠] x, deriv f y = 0 :=
    (accPt_iff_frequently_nhdsNE.mp h).mono fun _ hy => hy.2
  have t := a.smooth.deriv.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ x) q
  have d := is_const_of_deriv_eq_zero a.diff (fun y => t (mem_univ y)) (0+1) 0
  rw [a.period] at d
  linarith

end Herman
end
end ANNS.ChapterIII.Dynamics
