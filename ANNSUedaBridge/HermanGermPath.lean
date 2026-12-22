module

public import ANNSUedaBridge.HermanGermSmall
public import ANNSUedaBridge.HermanAbelCoordinate

/-! # ANNS III.3.11. An explicit quadratic path with matching endpoint derivatives. -/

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
open Renormalization Complex
open scoped ComplexConjugate
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
variable {T W : CircleDeg1Liftˣ} {b₁ b₂ : ℝ → ℝ} {δ : ℝ}
def pathCurve (s t x : ℝ) := s*(x+(t-1)*x^2/2)

theorem pathCurve_hol (s t x : ℝ) : AnalyticAt ℝ (pathCurve s t) x := by
  unfold pathCurve
  exact analyticAt_const.mul (analyticAt_id.add (analyticAt_const.mul
    (analyticAt_id.pow _)).div_const)

theorem pathCurve_deriv (s t x : ℝ) :
    deriv (pathCurve s t) x = s*((1-x)+t*x) := by
  have z := (hasDerivAt_id' x).add ((((hasDerivAt_id' x).pow 2).const_mul (t-1)).div_const 2)
  unfold pathCurve
  apply (z.const_mul s).deriv.trans
  ring

structure EndpointPath (T : CircleDeg1Liftˣ) (b : ℝ → ℝ) : Prop where
  reg : ∀ x, AnalyticAt ℝ b x
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < deriv b x
  start : b 0 = 0
  stop : b 1 = (T:CircleDeg1Lift) 0
  matchSlope : deriv b 1 = deriv (T:CircleDeg1Lift) 0 * deriv b 0

theorem SmoothPair.path (h : SmoothPair T) (q : 0 < (T:CircleDeg1Lift).translationNumber) :
    ∃ b, EndpointPath T b := by
  have v : 0 < (T:CircleDeg1Lift) 0 := by
    simpa using CircleDeg1Lift.lt_map_of_int_lt_translationNumber (T:CircleDeg1Lift)
      (show (↑(0:ℤ):ℝ) < (T:CircleDeg1Lift).translationNumber by simpa using q) 0
  let t := deriv (T:CircleDeg1Lift) 0
  let s := 2 * (T:CircleDeg1Lift) 0 / (t+1)
  have a : 0 < t := h.pos 0
  have b : 0 < s := by unfold s; positivity
  refine ⟨pathCurve s t,pathCurve_hol s t,?_,by simp [pathCurve],?_,?_⟩
  · intro x i
    rw [pathCurve_deriv]
    apply mul_pos b
    rcases i.2.eq_or_lt with e|e
    · subst x;simpa using a
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr e) (mul_nonneg a.le i.1)
  · unfold pathCurve s
    field_simp
    ring
  rw [pathCurve_deriv,pathCurve_deriv]
  change _ = t * _
  ring
end Herman
end
end ANNS.ChapterIII.Dynamics
