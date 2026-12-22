module

public import ANNSUedaBridge.HermanWallMargin

/-! # ANNS III.3.11. Holomorphy and overlaps on the corrected domain. -/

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
def weldedChart (A d : ℝ) (F : ℂ → ℂ) (P : ℂ ≃ₜ ℂ) := wallJoin A d F ∘ P.symm

theorem weldedChart_hol (p : Slopes N) (l : 1 ≤ A) (s : 0 ≤ d) (j : EdgeJet d 4 M F)
    (h : WallReal d F) (c : RealCorrection A u (wallBar A d F) (wallDz A d F) P)
    (b : 8*u ≤ 1/1000000) :
    AnalyticOnNhd ℂ (weldedChart A d F P) (weldZone A d) := by
  have k : DifferentiableOn ℂ (weldedChart A d F P) (weldZone A d) := fun _ v =>
    (wall_straighten p l s j h c (c.inside_wall b v)).differentiableWithinAt
  exact fun _ v => k.analyticAt ((weldZone_open A d).mem_nhds v)

theorem weldedChart_left (l : 1 ≤ A) (c : RealCorrection A u G B P)
    (b : 8*u ≤ 1/1000000) (i : |z.re| < 1/16) :
    weldedChart A d F P z = P.symm z := by
  apply wall_left_id
  linarith [(abs_le.mp (wall_margin c b z).1).2,(abs_lt.mp i).2]

theorem weldedChart_center (l : 1 ≤ A) (c : RealCorrection A u G B P)
    (b : 8*u ≤ 1/1000000) (i : |z.re| < 1/16) (a : |z.im| < d-1) :
    weldedChart A d F P (z+A) = weldedChart A d F P z + A + F (weldedChart A d F P z) := by
  obtain ⟨x,y⟩ := wall_margin c b z
  rw [weldedChart_left l c b i,weldedChart,comp_apply,c.back_shift]
  exact wall_inner_add (abs_lt.mpr (by constructor <;> linarith [abs_le.mp x,abs_lt.mp i]))
    (by linarith [abs_sub_abs_le_abs_sub (P.symm z).im z.im])
end Herman
end
end ANNS.ChapterIII.Dynamics
