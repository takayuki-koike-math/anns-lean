module

public import ANNSUedaBridge.HermanWallAnalytic

/-! # ANNS III.3.11. A real symmetric chart with distinct central and outer overlaps. -/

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
structure Welded (A d : ℝ) (F J : ℂ → ℂ) : Prop where
  long : 1 ≤ A
  tall : 5 ≤ d
  near : ∀ z, ‖J z-z‖ ≤ 1/100000
  mirror : ∀ z, J (conj z) = conj (J z)
  hol : AnalyticOnNhd ℂ J (weldZone A d)
  seam : ∀ z : ℂ, |z.re| < 1/16 → |z.im| < d-1 → J (z+A) = J z + A + F (J z)
  high : ∀ z : ℂ, |z.re| < 1/16 → d+2 < |z.im| → J (z+A) = J z + A

theorem weldedChart_high (c : RealCorrection A u G B P)
    (b : 8*u ≤ 1/1000000) (i : d+2 < |z.im|) :
    weldedChart A d F P (z+A) = weldedChart A d F P z + A := by
  have e := abs_sub_abs_le_abs_sub z.im (P.symm z).im
  rw [abs_sub_comm] at e
  have a : d < |(P.symm z).im| := by linarith [(wall_margin c b z).2]
  rw [weldedChart,comp_apply,comp_apply,c.back_shift,wall_outer_id (z:=P.symm z+A) (d:=d) (by simpa using a),
    wall_outer_id a]

theorem weldedChart_near (c : RealCorrection A u G B P) (b : 8*u ≤ 1/1000000)
    (j : EdgeJet d 4 M F) (m : M ≤ 1/1000000) (z : ℂ) :
    ‖weldedChart A d F P z-z‖ ≤ 1/100000 := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (P.symm z) _).trans
  rw [weldedChart,comp_apply]
  linarith [j.wall_near A (P.symm z),c.back z]
end Herman
end
end ANNS.ChapterIII.Dynamics
