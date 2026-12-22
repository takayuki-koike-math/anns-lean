module

public import ANNSUedaBridge.TransferPencil

/-! # ANNS III.3.12. Maximum principle in the coefficient variable at every iteration. -/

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


/-- Boundary control in the coefficient disk propagates to its interior.
Analyticity of the next iterate and the bound on the present one have
to be proved together, since f may be defined only on a small disk. -/
theorem maximum (hs : 0 < s)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (h : ∀ c : ℂ, ‖c‖ = s → Confined (vary f c) δ R)
    (hz : z ∈ ball 0 δ) (n : ℕ) :
    AnalyticOnNhd ℂ (fun c => (vary f c)^[n] z) (closedBall 0 s) ∧
      ∀ c ∈ closedBall (0 : ℂ) s, (vary f c)^[n] z ∈ closedBall 0 R := by
  have step (m : ℕ) (hd : AnalyticOnNhd ℂ (fun c => (vary f c)^[m] z) (closedBall 0 s)) :
      ∀ c ∈ closedBall (0 : ℂ) s, (vary f c)^[m] z ∈ closedBall 0 R := by
    have hg : DiffContOnCl ℂ (fun c => (vary f c)^[m] z) (ball 0 s) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hs.ne']
      exact hd.differentiableOn
    intro c hc
    rw [mem_closedBall_zero_iff]
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg
    · rw [frontier_ball _ hs.ne']
      exact fun t ht => (mem_ball_zero_iff.mp (h t (mem_sphere_zero_iff_norm.mp ht) m hz)).le
    · rwa [closure_ball _ hs.ne']
  induction n with
  | zero =>
    have hd : AnalyticOnNhd ℂ (fun _ : ℂ => z) (closedBall 0 s) := fun _ _ => analyticAt_const
    exact ⟨hd,step 0 hd⟩
  | succ n ih =>
    suffices h' : AnalyticOnNhd ℂ (fun c => (vary f c)^[n+1] z) (closedBall 0 s) from
      ⟨h',step _ h'⟩
    simp only [iterate_succ_apply' (vary f _),show ∀ c w, vary f c w = f w + c*w^2 from
      fun _ _ => rfl]
    exact (hf.comp ih.1 (fun {c} hc => ih.2 c hc)).add (analyticOnNhd_id.mul (ih.1.pow _))

end Transfer
end
end ANNS.ChapterIII.Dynamics
