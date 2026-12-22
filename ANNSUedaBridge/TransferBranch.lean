module

public import ANNSUedaBridge.TransferCover

/-! # ANNS III.3.12. Analytic continuation of a fibre over a parameter disk. -/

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
variable {X : Type*} [TopologicalSpace X] {U : Set X}
variable {r R δ : ℝ} {a b c z w : ℂ} {g : ℂ → ℂ} {F : ℂ × ℂ → ℂ} {p : ℂ × ℂ}


/-- Lift a holomorphic target in the second coordinate through a regular
family in a closed bidisk, specifying any single initial point of the lift. -/
theorem branch (hF : AnalyticOnNhd ℂ F (closedBall 0 r ×ˢ closedBall 0 R))
    (hg : AnalyticOnNhd ℂ g (ball 0 r)) (ha : a ∈ ball 0 r) (hz : z ∈ closedBall 0 R)
    (he : F (a,z) = g a)
    (hreg : ∀ t ∈ ball 0 r, ∀ y ∈ closedBall 0 R, F (t,y) = g t →
      y ∈ ball 0 R ∧ deriv (fun u => F (t,u)) y ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (ball 0 r) ∧ h a = z ∧
      ∀ t ∈ ball 0 r, h t ∈ ball 0 R ∧ F (t,h t) = g t := by
  let K := closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) R
  let P : ℂ × ℂ → ℂ × ℂ := fun q => (q.1,F q)
  let φ : ℂ → ℂ × ℂ := fun x => (x,g x)
  have hc : ContinuousOn P K := continuous_fst.continuousOn.prodMk hF.continuousOn
  have hd : DifferentiableOn ℂ φ (ball 0 r) :=
    differentiableOn_id.prodMk hg.differentiableOn
  have hr : ∀ t ∈ ball 0 r, ∀ y ∈ K, P y = φ t →
      y ∈ interior K ∧ ∃ L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
        HasStrictFDerivAt P (L : _ →L[ℂ] _) y := by
    rintro t ht ⟨x,w⟩ hy h
    have hx : x = t := congrArg Prod.fst h
    subst x
    obtain ⟨hw,hw'⟩ := hreg t ht w hy.2 (congrArg Prod.snd h)
    refine ⟨?_,regular_skew (hF _ hy) hw'⟩
    exact mem_interior_iff_mem_nhds.mpr (prod_mem_nhds (closedBall_mem_nhds_of_mem ht)
      (closedBall_mem_nhds_of_mem hw))
  obtain ⟨S,hS,hSa,hs⟩ := regular_lift ((isCompact_closedBall (0 : ℂ) r).prod
    (isCompact_closedBall (0 : ℂ) R)) hc hd ha (v := (a,z))
      ⟨ball_subset_closedBall ha,hz⟩ (Prod.ext rfl he) hr
  refine ⟨fun t => (S t).2,hS.snd.analyticOnNhd isOpen_ball,congrArg Prod.snd hSa,?_⟩
  intro t ht
  obtain ⟨hy,hy'⟩ := hs t ht
  have h : F (t,(S t).2) = g t := by
    have hf : (S t).1 = t := congrArg Prod.fst hy'
    rw [show (t,(S t).2) = S t from Prod.ext hf.symm rfl]
    exact congrArg Prod.snd hy'
  exact ⟨(hreg t ht _ hy.2 h).1,h⟩

end Transfer
end
end ANNS.ChapterIII.Dynamics
