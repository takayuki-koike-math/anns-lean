module

public import ANNSUedaBridge.TransferAvoid

/-! # ANNS III.3.12. Inverse iterates with a prescribed derivative. -/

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


/-- In the absence of critical preimages all inverse iterates exist on
the same disk. The derivative at the fixed point is tracked exactly. -/
theorem Disk.inverse_iterates (d : Disk f R) (h : Avoids f R δ) (hδ : 0 < δ)
    (hs : δ ≤ R) (n : ℕ) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 δ) ∧ g 0 = 0 ∧
      (∀ x ∈ ball 0 δ, g x ∈ ball 0 R ∧ Inside f R (g x) n ∧ f^[n] (g x) = x) ∧
      (deriv f 0)^n * deriv g 0 = 1 := by
  induction n with
  | zero =>
    refine ⟨id,fun _ _ => analyticAt_id,rfl,fun _ hx => ⟨ball_subset_ball hs hx,?_,rfl⟩,by simp⟩
    exact fun _ hj => (Nat.not_lt_zero _ hj).elim
  | succ n ih =>
    obtain ⟨g,hg,hz,ht,hd⟩ := ih
    obtain ⟨k,hk,hk0,he⟩ := d.inverse h hδ hg hz ht
    refine ⟨k,hk,hk0,?_,?_⟩
    · intro x hx
      obtain ⟨hm,heq⟩ := he x hx
      obtain ⟨_,hi,hx'⟩ := ht x hx
      rw [← heq] at hi hx'
      exact ⟨hm,hi.cons hm,hx'⟩
    · have hcomp : HasDerivAt (f ∘ k) (deriv f 0 * deriv k 0) 0 :=
        d.germ.differentiableAt.hasDerivAt.comp_of_eq 0
          (hk 0 (mem_ball_self hδ)).differentiableAt.hasDerivAt hk0.symm
      have hd' : deriv g 0 = deriv f 0 * deriv k 0 :=
        (hcomp.congr_of_eventuallyEq ((show ∀ᶠ x in 𝓝 (0 : ℂ), x ∈ ball 0 δ from ball_mem_nhds _ hδ).mono fun x hx =>
          (he x hx).2.symm)).deriv
      rw [pow_succ,mul_assoc,← hd',hd]

end Transfer
end
end ANNS.ChapterIII.Dynamics
