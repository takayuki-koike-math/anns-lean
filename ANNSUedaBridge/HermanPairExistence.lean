module

public import ANNSUedaBridge.HermanPairBounds

/-! # ANNS III.3.11. A prescribed radius and error for the two returns. -/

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
open Complex
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r R d K C : ℝ}
variable {B : ℂ → ℂ} {A : ℝ ≃o ℝ} {ε : ℝ}
theorem Circuit.pairs (c : Circuit V H θ) (p : 0 < R) (o : 0 < ε) (l : ε ≤ 1) :
    ∀ᶠ k in atTop, ∃ x F G b,
      ReturnPair (localReturn V θ (2*k) x) (localReturn V θ (2*k+1) x) F G R b ε := by
  obtain ⟨F,r,K,a⟩ := c.smooth.taylor
  obtain ⟨E,u,h,q⟩ := a.rooms c p (show 0 < ε/4 by positivity) (by linarith)
    (by positivity : 0 < ε/(32*R))
  rw [le_div_iff₀ (by positivity)] at h
  filter_upwards [q] with k t
  obtain ⟨x,i⟩ := t
  exact ⟨x,_,_,_,i.pair (by linarith) (by linarith)⟩

theorem ReturnPair.axis_scale (p : ReturnPair P Q F G R b d) (x : ℝ) :
    scaled P F ((x/firstLength P:ℝ):ℂ) =
      (((P:CircleDeg1Lift) x / firstLength P:ℝ):ℂ) := by
  rw [scaled,← ofReal_mul,mul_div_cancel₀ _ p.unit.ne',p.axis,ofReal_div]

theorem ReturnPair.real (p : ReturnPair P Q F G R b d) (x : ℝ) :
    starRingEnd ℂ (discrepancy P F x) = discrepancy P F x := by
  rw [discrepancy,scaled,← ofReal_mul,p.axis]
  simp
end Herman
end
end ANNS.ChapterIII.Dynamics
