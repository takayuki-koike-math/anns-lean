module

public import ANNSUedaBridge.WeldingRigidity

/-! # ANNS III.3.11. Smooth boundary traces and their composition. -/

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

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

/-- Local smooth extensions of a trace on the circle in real coordinates. -/
def Smooth (k : ℂ → ℂ) : Prop :=
  ∀ x ∈ rim, ∃ K : ℂ → ℂ, ContDiffAt ℝ ∞ K x ∧ K =ᶠ[𝓝[rim] x] k

theorem Smooth.congr (p : Smooth k) (v : EqOn k l rim) : Smooth l := by
  intro x hx
  obtain ⟨K,w,e⟩ := p _ hx
  exact ⟨K,w,e.trans (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ y => v y))⟩

theorem Smooth.continuousOn (p : Smooth k) : ContinuousOn k rim := by
  intro x hx
  obtain ⟨K,w,e⟩ := p _ hx
  exact w.continuousAt.continuousWithinAt.congr_of_eventuallyEq e.symm
    (e.eq_of_nhdsWithin hx).symm

theorem Smooth.comp (p : Smooth k) (q : Smooth l) (h : MapsTo l rim rim) :
    Smooth (k ∘ l) := by
  intro x hx
  obtain ⟨K,w,e⟩ := p _ (h hx)
  obtain ⟨L,r,t⟩ := q _ hx
  refine ⟨K ∘ L,ContDiffAt.comp x (by rw [t.eq_of_nhdsWithin hx]; exact w) r,?_⟩
  have u := (q.continuousOn x hx).tendsto_nhdsWithin (t := rim) h
  filter_upwards [t,u.eventually e] with y hy z
  rw [comp_apply,hy,comp_apply]
  exact z

theorem TraceAnalytic.smooth (t : TraceAnalytic k) : Smooth k := by
  obtain ⟨K,h,e⟩ := t
  intro x hx
  exact ⟨K,(h _ hx).restrictScalars.contDiffAt,
    eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hy => e hy)⟩

theorem Smooth.param (t : Smooth k) {p : ℝ → ℂ} (m : ∀ z, p z ∈ rim)
    (h : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (k ∘ p) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨K,w,e⟩ := t _ (m x)
  have q : Tendsto p (𝓝 x) (𝓝[rim] (p x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.continuous.continuousAt,Eventually.of_forall m⟩
  exact (w.comp x h.contDiffAt).congr_of_eventuallyEq (q.eventually e.symm)

end Welding
end
end ANNS.ChapterIII.Dynamics
