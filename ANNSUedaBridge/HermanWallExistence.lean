module

public import ANNSUedaBridge.HermanWallWeld

/-! # ANNS III.3.11. One tolerance for every period and every height. -/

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
theorem universal_welding :
    ∃ M : ℝ, 0 < M ∧ M ≤ 1/1000000 ∧
      ∀ A d F, 1 ≤ A → 5 ≤ d → EdgeJet d 4 M F → WallReal d F →
        ∃ J, Welded A d F J := by
  obtain ⟨N,M,p,k,m,b,g⟩ := universal_correction
  refine ⟨M,k,m,?_⟩
  intro A d F l s j h
  have t : 0 ≤ d := by linarith
  obtain ⟨P,c⟩ := g A d F l t j
  refine ⟨weldedChart A d F P,l,s,weldedChart_near c b j m,?_,
    weldedChart_hol p l t j h c b,fun _ i a => weldedChart_center l c b i a,
    fun _ _ i => weldedChart_high c b i⟩
  intro z
  rw [weldedChart,comp_apply,comp_apply,c.back_mirror,h.join_mirror]

theorem Welded.reg (h : Welded A d F J) (i : -1/16 < z.re) (a : z.re-A < 1/16)
    (p : |z.im| < d-1 ∨ d+2 < |z.im| ∨ z.re-A < -1) : AnalyticAt ℂ J z :=
  h.hol z ⟨i,a,p⟩

theorem Welded.real (h : Welded A d F J) (x : ℝ) : ↑(J x).re = J x := by
  have u := h.mirror x
  rw [conj_ofReal] at u
  apply Complex.ext <;> simp [conj_eq_iff_im.mp u.symm]
end Herman
end
end ANNS.ChapterIII.Dynamics
