module

public import ANNSUedaBridge.TransferDisk

/-! # ANNS III.3.12. A critical point escaping the disk misses a neighborhood of the fixed point. -/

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
variable {r R δ s : ℝ} {a b c z w : ℂ} {f g : ℂ → ℂ} {n m : ℕ}


/-- While an orbit stays inside, it cannot send a critical point to the
specified neighborhood of 0. -/
def Avoids (f : ℂ → ℂ) (R δ : ℝ) : Prop :=
  ∀ z ∈ ball 0 R, deriv f z = 0 → ∀ i, Inside f R z i → f^[i] z ∉ ball 0 δ

theorem Disk.avoids (d : Disk f R) (hc : c ∈ ball 0 R) (h' : deriv f c = 0)
    (he : f^[n] c ∉ ball 0 R) : ∃ δ, 0 < δ ∧ δ ≤ R ∧ Avoids f R δ := by
  have hne : f^[n] c ≠ 0 := ne_of_mem_of_not_mem d.center he |>.symm
  obtain ⟨δ,hδ,hδR,ha⟩ := d.away hne
  refine ⟨δ,hδ,hδR,?_⟩
  intro z hz hd i hi
  have heq := d.unique z hz c hc hd h'
  subst z
  exact ha i (le_of_not_gt fun h => he (hi n h))

theorem Disk.inverse (d : Disk f R) (h : Avoids f R δ) (hδ : 0 < δ)
    (hg : AnalyticOnNhd ℂ g (ball 0 δ)) (hz : g 0 = 0)
    (ht : ∀ x ∈ ball 0 δ, g x ∈ ball 0 R ∧ Inside f R (g x) n ∧ f^[n] (g x) = x) :
    ∃ k : ℂ → ℂ, AnalyticOnNhd ℂ k (ball 0 δ) ∧ k 0 = 0 ∧
      ∀ x ∈ ball 0 δ, k x ∈ ball 0 R ∧ f (k x) = g x := by
  refine branch (F := fun p => f p.2) (fun _ hp => (d.analytic _ hp.2).comp analyticAt_snd)
    hg (mem_ball_self hδ) (ball_subset_closedBall d.center) (d.zero.trans hz.symm) ?_
  intro x hx y hy he
  change f y = g x at he
  obtain ⟨hm,hi,hx'⟩ := ht x hx
  rw [← he] at hm hi hx'
  have hy' := d.inverse_mem hy (ball_subset_closedBall hm)
  exact ⟨hy',fun hd => h y hy' hd (n+1) (hi.cons hy') (by rw [iterate_succ_apply,hx']; exact hx)⟩

end Transfer
end
end ANNS.ChapterIII.Dynamics
