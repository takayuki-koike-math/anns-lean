module

public import ANNSUedaBridge.TransferLanding

/-! # ANNS III.3.12. Simultaneous continuation of all points landing on the outer boundary. -/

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
variable {r R δ s : ℝ} {a b c z w : ℂ} {f g : ℂ → ℂ} {n m : ℕ} {F : ℂ × ℂ → ℂ}


theorem Family.move (d : Family F r R) (ha : a ∈ ball 0 r)
    (h : Hits (fun w => F (a,w)) R n z) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 r) ∧ g a = z ∧
      ∀ t ∈ ball 0 r, Hits (fun w => F (t,w)) R n (g t) := by
  induction n generalizing z with
  | zero =>
    exact ⟨fun _ => z,fun _ _ => analyticAt_const,rfl,
      fun _ _ => ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim,h.2⟩⟩
  | succ n ih =>
    obtain ⟨k,hk,hka,hkt⟩ := ih h.tail
    obtain ⟨g,hg,hga,hgt⟩ := branch d.analytic hk ha h.closed hka.symm
      (fun t ht y hy he => by
        have h' := hkt t ht
        rw [← he] at h'
        exact h'.regular (d.disk t ht) (d.multiplier t ht) hy)
    refine ⟨g,hg,hga,?_⟩
    intro t ht
    have h' := hkt t ht
    obtain ⟨hm,he⟩ := hgt t ht
    rw [← he] at h'
    exact h'.pre hm

end Transfer
end
end ANNS.ChapterIII.Dynamics
