module

public import ANNSUedaBridge.WeightAdditive

/-! # ANNS IV.3.4. The constant coefficient splits reduction to the center. -/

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

/-- Local equation of the center of weight one. Its domain may be an arbitrarily
small neighborhood in the base, as in a bundle trivialization. -/
structure Axis (d : Dilation C) (p : C) where
  w : Stalk p.val
  f : X → ℂ
  represents : w.val = ↑f
  generates : Ideal.span {w} = ideal C p.val
  linear : ∀ᶠ y in 𝓝 p.val,∀ t : ℂ, f (d.act t y) = t * f y

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem center_tendsto (p : C) :
    Tendsto (d.act 0) (𝓝 p.val) (𝓝 p.val) := by
  simpa only [d.fixed 0 p p.property] using ((d.parameter 0).continuousAt (x:=p.val)).tendsto

theorem constant_term {a : Stalk p.val} (h : a.val = ↑f) :
    (d.coefficient p 0 a).val = ↑(f ∘ d.act 0) := by
  rw [d.coefficient_apply 0 h]
  apply Filter.Germ.coe_eq.mpr
  filter_upwards with y
  simp [weight,coeff]

theorem in_ideal (p : C) (a : Stalk p.val) :
    a - d.coefficient p 0 a ∈ ideal C p.val := by
  obtain ⟨f,hf,_⟩ := a.property
  have t : (a - d.coefficient p 0 a).val = ↑(fun y => f y - f (d.act 0 y)) := by
    change a.val - (d.coefficient p 0 a).val = _
    rw [d.constant_term hf.symm,← hf]
    rfl
  apply (mem_centerStalkIdeal_representative 𝓘(ℂ,ℂ × ℂ) C p.val _ _ t.symm).mpr
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact sub_eq_zero.mpr (congrArg f (d.fixed 0 y hy).symm)

theorem zero_ideal (p : C) (a : Stalk p.val) (h : a ∈ ideal C p.val) :
    d.coefficient p 0 a = 0 := by
  obtain ⟨f,hf,_⟩ := a.property
  have v := (mem_centerStalkIdeal_representative 𝓘(ℂ,ℂ × ℂ) C p.val a f hf).mp h
  apply Subtype.ext
  rw [d.constant_term hf.symm]
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  have u : Tendsto (d.act 0) (𝓝 p.val) (𝓝[C] p.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨d.center_tendsto p,Eventually.of_forall d.center⟩
  exact u.eventually v

end Dilation
end
end ANNS.ChapterIV.JetTopology
