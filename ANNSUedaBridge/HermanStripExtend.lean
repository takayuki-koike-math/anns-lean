module

public import ANNSUedaBridge.HermanStripPeriod
public import ANNSUedaBridge.ExteriorCover

/-! # ANNS III.3.11. Complexify an analytic lift on a strip and recover its prescribed real determination. -/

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
variable {H J : ℂ → ℂ}

theorem analytic_strip (m : AnalyticOnNhd ℝ (V:CircleDeg1Lift) univ) :
    ∃ (r : ℝ) (H : ℂ → ℂ), 0 < r ∧ AnalyticOnNhd ℂ H (band r) ∧
      ∀ x : ℝ, H x = ((V:CircleDeg1Lift) x:ℂ) := by
  obtain ⟨G,b⟩ := Collar.extend (g:=unitCircleHomeomorph V) (f:=(V:CircleDeg1Lift))
    (fun x => m x (mem_univ _)) (fun x => (point_map V x).symm)
  have eq (x : ℝ) : G (CircleKAM.turn x) = CircleKAM.turn ((V:CircleDeg1Lift) x) := by
    rw [circle,b.agrees,circle]
    exact congrArg (fun z : Circle => (z:ℂ)) (point_map V x)
  have c (x : ℝ) : AnalyticAt ℂ G (CircleKAM.turn x) := by rw [circle]; exact b.hol _
  have u (x : ℝ) : ∀ᶠ z in 𝓝 (x:ℂ), AnalyticAt ℂ G (CircleKAM.turn z) ∧ G (CircleKAM.turn z) ≠ 0 := by
    have j : G (CircleKAM.turn x) ≠ 0 := by rw [eq,turn_formula]; exact exp_ne_zero _
    exact ((turn_hol x).continuousAt.tendsto).eventually
      ((c x).eventually_analyticAt.and ((c x).continuousAt.eventually_ne j))
  obtain ⟨t,p,o⟩ := periodic_strip u (by intro z hz n; rwa [turn_int])
  have pos : (0:ℂ) ∈ strip t := by simp [strip,p]
  let _ : ContractibleSpace (strip t) := (open_band_convex t).contractibleSpace ⟨_,pos⟩
  have sc : IsSimplyConnected (strip t) := by unfold IsSimplyConnected; infer_instance
  have c₀ : (2*Real.pi*I:ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  have l : strip t ⊆ band t := fun z hz => (show |z.im| < t from hz).le
  obtain ⟨H,d,a,_⟩ := logarithmic_lift (V:=V) (G:=G ∘ CircleKAM.turn) sc (strip_open t)
    (fun z hz => (o z (l hz)).1.comp (turn_hol z)) (fun z hz => (o z (l hz)).2)
    (strip_axis p) c₀ (fun x => (eq x).trans (turn_formula _))
  exact ⟨t/2,H,by positivity,fun z hz => d z ((show |z.im| ≤ t/2 from hz).trans_lt
    (by linarith)),a⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
