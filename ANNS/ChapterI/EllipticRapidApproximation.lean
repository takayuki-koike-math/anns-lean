module

public import ANNS.ChapterI.EllipticMovingCarriers

/-! # Simultaneous approximation with rapid decay of the output errors

The t-th approximation satisfies the finite family of conditions of orders 0 through t. Continuity and density suffice.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem dense_rapid_approximation {i : Z → X} (hi : DenseRange i)
    {L : X → Y} (hL : Continuous L) (u : X) :
    ∃ s : ℕ → Z,Tendsto (fun t ↦ i (s t)) atTop (𝓝 u) ∧
      ∀ p : ℕ,Tendsto (fun t ↦ ((stepSize t : ℂ)⁻¹ ^ p) • (L (i (s t)) - L u)) atTop (𝓝 0) := by
  let e := fun (t p : ℕ) (x : X) ↦ ((stepSize t : ℂ)⁻¹ ^ p) • (L x - L u)
  have h (t : ℕ) : ∃ z : Z,dist (i z) u < stepSize t ∧
      ∀ p : Fin (t+1),dist (e t p (i z)) 0 < stepSize t := by
    have he (p : Fin (t+1)) : ∀ᶠ x in 𝓝 u,dist (e t p x) 0 < stepSize t := by
      have hc : Continuous (e t p) := by unfold e; fun_prop
      exact ((hc.tendsto u).dist (tendsto_const_nhds (x := (0:Y)))).eventually
        (gt_mem_nhds (by simpa [e] using stepSize_pos t : dist (e t p u) 0 < stepSize t))
    have hh : ∀ᶠ x in 𝓝 u,dist x u < stepSize t := Metric.ball_mem_nhds _ (stepSize_pos t)
    have hv : ∀ᶠ x in 𝓝 u, dist x u < stepSize t ∧
        ∀ p : Fin (t+1),dist (e t p x) 0 < stepSize t :=
      hh.and (eventually_all.mpr he)
    obtain ⟨_,hh,z,rfl⟩ := mem_closure_iff_nhds.mp (hi u) _ hv
    exact ⟨z,hh⟩
  choose s hs hs' using h
  refine ⟨s,Metric.tendsto_nhds.mpr ?_,fun p ↦ Metric.tendsto_nhds.mpr ?_⟩
  · intro ε hε
    filter_upwards [stepSize_zero.eventually (gt_mem_nhds hε)] with t ht
    exact (hs t).trans ht
  · intro ε hε
    filter_upwards [stepSize_zero.eventually (gt_mem_nhds hε),eventually_ge_atTop p] with t ht hp
    exact (hs' t ⟨p,by omega⟩).trans ht

end ANNS.EllipticLocal
