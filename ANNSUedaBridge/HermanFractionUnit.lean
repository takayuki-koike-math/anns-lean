module

public import ANNSUedaBridge.HermanFractionStep

/-! # ANNS III.3.11. Normalize the ratio at the rigid rotation before taking its logarithm. -/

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
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
def unitRatio (A d : ℝ) (F J : ℂ → ℂ) (z : ℂ) :=
  rotationRatio A d F J (CircleKAM.turn z) / periodExp A 1

theorem periodExp_ne (A : ℝ) (z : ℂ) : periodExp A z ≠ 0 := turn_nonzero _

theorem PeriodData.unitRatio_reg (h : PeriodData A d r F J) (i : z ∈ strip (r+3)) :
    AnalyticAt ℂ (unitRatio A d F J) z :=
  ((h.ratio_analytic (inAnnulus_nhds i)).comp (turn_hol z)).div_const

theorem PeriodData.unitRatio_near (h : PeriodData A d r F J) (i : z ∈ band (r+3)) :
    ‖unitRatio A d F J z-1‖ ≤ 1/100 := by
  rw [unitRatio,div_sub_one (periodExp_ne _ _),norm_div,periodExp_one,div_one]
  exact h.ratio_near (turn_annulus i)

theorem unitRatio_integer (A d : ℝ) (F J : ℂ → ℂ) (n : ℤ) (z : ℂ) :
    unitRatio A d F J (z+n) = unitRatio A d F J z := by
  rw [unitRatio,turn_int,unitRatio]
end Herman
end
end ANNS.ChapterIII.Dynamics
