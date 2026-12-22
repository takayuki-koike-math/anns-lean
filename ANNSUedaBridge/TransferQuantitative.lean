module

public import ANNSUedaBridge.TransferMaximum

/-! # ANNS III.3.12. Transfer with a common radius for classes of germs. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Transfer
variable {r s R K δ : ℝ} {a b c z w μ : ℂ} {f g ρ : ℂ → ℂ} {m n : ℕ}


/-- Quantitative transfer from the quadratic map. In particular the
same radius works for every collection of germs with a common Scale. -/
theorem Scale.transfer (d : Scale f r) (hp : 0 < δ) (hb : δ ≤ 4)
    (h : Confined (fun z => deriv f 0 * z + z^2) δ 4) :
    Confined f (r/2 * (δ^3/4^2)) (r*4) := by
  have hr := d.pos
  have hs : 0 < r/2 := by positivity
  have hs' := half_lt_self hr
  have he : Confined (fun z => pencil f (0,z)) δ 4 := by
    simpa only [pencil_zero] using h
  have hc (c : ℂ) (ha : ‖c‖ = (r/2)⁻¹) :
      Confined (vary f c) (r/2 * (δ^3/4^2)) (r/2*4) :=
    vary_bound d.zero hs (fun _ ht => d.family.uniform hp hb he ht.le) ha
  have hl : r/2*4 < r*4 := by linarith
  intro n z hz
  have hv := (maximum (inv_pos.mpr hs)
    (d.analytic.mono (closedBall_subset_closedBall hl.le)) hc hz n).2 0
      (mem_closedBall_self (inv_pos.mpr hs).le)
  rw [show vary f 0 = f from funext fun w => by simp [vary]] at hv
  exact closedBall_subset_ball hl hv

theorem Scale.linearizes (d : Scale f r)
    (hg : Linearizing (fun z => deriv f 0 * z + z^2) (deriv f 0) g) :
    ∃ k, Linearizing f (deriv f 0) k := by
  obtain ⟨δ,hp,hb,h⟩ := confined_of_linearizing (by fun_prop) d.unit hg
    (by norm_num : (0:ℝ) < 4)
  have hr := d.pos
  exact (d.transfer hp hb h).linearizes (by positivity) (by positivity)
    (d.analytic.differentiableOn.mono ball_subset_closedBall) d.zero d.unit

end Transfer
end
end ANNS.ChapterIII.Dynamics
