module

public import ANNS.ChapterI.ComplexTorusAEPeriodic
public import ANNS.ChapterI.ComplexTorusNativeEnergy
public import ANNS.ChapterI.LocalWeakDbarProduct

/-! # I.8.38: pass from actual a.e. periodic local weak data to native smoothing

Both the function and every weak d-bar representative descend from local L2
and a.e. lattice invariance. The resulting torus classes satisfy the same
weak equations. Their native smooth mollifications are pointwise the
convolutions of the original local data, not just of a chosen Lp representative.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology
open scoped ContDiff Manifold Convolution

namespace ANNS.ComplexTorus
open WeakWirtinger

theorem descend_weak_dbar {n : ℕ} {f : Space n → ℂ} {g : Fin n → Space n → ℂ}
    (hf : LocalLp.On f 2 volume univ) (hg : ∀ j,LocalLp.On (g j) 2 volume univ)
    (hfp : AEPeriodic f) (hgp : ∀ j,AEPeriodic (g j))
    (hw : ∀ j,LocalWeakWirtinger.HasDbarOn univ f (g j) j) :
    ∃ (u : TorusL2.Space (2*n)) (v : Fin n → TorusL2.Space (2*n)),
      lift (u : _ → ℂ)=ᵐ[volume] f ∧
      (∀ j,lift (v j : _ → ℂ)=ᵐ[volume] g j) ∧
      ∀ j,LocalWeakWirtinger.HasDbarOn univ (lift (u : _ → ℂ)) (lift (v j : _ → ℂ)) j := by
  obtain ⟨u,hu⟩ := exists_torusL2_of_aePeriodic hf hfp
  choose v hv using fun j ↦ exists_torusL2_of_aePeriodic (hg j) (hgp j)
  refine ⟨u,v,hu,hv,fun j ↦ (hw j).congr MeasurableSet.univ ?_ ?_⟩
  · simpa only [Measure.restrict_univ] using hu.symm
  · simpa only [Measure.restrict_univ] using (hv j).symm

theorem periodize_original_data {n : ℕ} {θ : Space n → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ)
    (u : TorusL2.Space (2*n)) {f : Space n → ℂ}
    (hu : lift (u : _ → ℂ)=ᵐ[volume] f) :
    lift (periodize hc hs u)=PointwiseMollifiers.point volume θ f := by
  rw [periodize_lift]
  exact MeasureTheory.convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) Filter.EventuallyEq.rfl hu

end ANNS.ComplexTorus

namespace ANNS.ComplexTorusNative
open WeakWirtinger

def smoothMollify {n : ℕ} {θ : Space n → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (u : TorusL2.Space (2*n)) :
    SmoothFunction n := smoothFunctionEquiv n (ComplexTorus.smoothPeriodize hc hs u)

theorem smoothMollify_apply {n : ℕ} {θ : Space n → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (u : TorusL2.Space (2*n))
    (x : TorusL2.Torus (2*n)) : smoothMollify hc hs u x=ComplexTorus.periodize hc hs u x := rfl

theorem smoothMollify_original_data {n : ℕ} {θ : Space n → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (u : TorusL2.Space (2*n))
    {f : Space n → ℂ} (hu : ComplexTorus.lift (u : _ → ℂ)=ᵐ[volume] f) :
    (smoothMollify hc hs u) ∘ ComplexTorus.quotient n=PointwiseMollifiers.point volume θ f :=
  ComplexTorus.periodize_original_data hc hs u hu

theorem smoothMollify_dbar {n : ℕ} {θ : Space n → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (u v : TorusL2.Space (2*n))
    (j : Fin n) (hw : LocalWeakWirtinger.HasDbarOn univ
      (ComplexTorus.lift (u : _ → ℂ)) (ComplexTorus.lift (v : _ → ℂ)) j) :
    dbar j (smoothMollify hc hs u)=smoothMollify hc hs v := by
  rw [smoothMollify,dbar_equiv,ComplexTorus.smoothPeriodize_dbar hc hs u v j hw]
  rfl

theorem smoothMollify_graph_tendsto {n : ℕ} {ι : Type*} (θ : ι → Space n → ℝ)
    (hc : ∀ i,ContDiff ℝ ∞ (θ i)) (hs : ∀ i,HasCompactSupport (θ i))
    (hn : ∀ i x,0 ≤ θ i x) (hm : ∀ i,∫ x,θ i x=1)
    (l : Filter ι) (r : ι → ℝ) (hr : Tendsto r l (𝓝 0))
    (hb : ∀ i x,θ i x ≠ 0 → ‖x‖ ≤ r i)
    (u : TorusL2.Space (2*n)) (v : Fin n → TorusL2.Space (2*n))
    (hw : ∀ j,LocalWeakWirtinger.HasDbarOn univ
      (ComplexTorus.lift (u : _ → ℂ)) (ComplexTorus.lift (v j : _ → ℂ)) j) :
    Tendsto (fun i ↦ (toL2 n (smoothMollify (hc i) (hs i) u),
      fun j ↦ toL2 n (dbar j (smoothMollify (hc i) (hs i) u)))) l (𝓝 (u,v)) := by
  simp_rw [smoothMollify_dbar _ _ _ _ _ (hw _)]
  exact (ComplexTorus.periodize_graph_tendsto θ hc hs hn hm l r hr hb u v hw).2

end ANNS.ComplexTorusNative
