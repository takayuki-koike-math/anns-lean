module

public import ANNSUedaBridge.FiberDilation
public import ANNSUedaBridge.GermPost
public import ANNSUedaBridge.AmbientLocal

/-! # ANNS IV.3.4. Homogeneous coefficients act locally on holomorphic germs along the center. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}


open Homogeneous
namespace Dilation
variable (d : Dilation C)
variable {p : C} {W : Set X} {f g : X → ℂ}

/-- Germ at p of a function holomorphic in a neighborhood of p. -/
def asGerm (p : C) (f : X → ℂ) (h : ∀ᶠ y in 𝓝 p.val, ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f y) :
    Stalk p.val :=
  ⟨↑f, f, rfl, by rwa [nhdsSet_singleton]⟩

theorem near_weight (p : C) (n : ℕ) {f : X → ℂ}
    (h : ∀ᶠ y in 𝓝 p.val, ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f y) :
    ∀ᶠ y in 𝓝 p.val, ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (d.weight n f) y := by
  have q : Tendsto (d.act 0) (𝓝 p.val) (𝓝 p.val) := by
    simpa only [d.fixed 0 p p.property] using ((d.parameter 0).continuousAt (x:=p.val)).tendsto
  exact (q.eventually h).mono fun _ hy => d.hol_weight n hy

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem congr_weight (p : C) (n : ℕ) (h : f =ᶠ[𝓝 p.val] g) :
    d.weight n f =ᶠ[𝓝 p.val] d.weight n g := by
  have q : Tendsto (d.act 0) (𝓝 p.val) (𝓝 p.val) := by
    simpa only [d.fixed 0 p p.property] using ((d.parameter 0).continuousAt (x:=p.val)).tendsto
  filter_upwards [q.eventually h.eventually_nhds] with y hy
  have t : (fun z => f (d.act z y)) =ᶠ[𝓝 0] fun z => g (d.act z y) :=
    (d.time y).continuousAt.eventually hy
  unfold weight coeff
  rw [t.iteratedDeriv_eq]

end Dilation
end
end ANNS.ChapterIV.JetTopology
