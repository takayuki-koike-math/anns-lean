module

public import ANNSUedaBridge.WeightIdeal
public import ANNSUedaBridge.WeightShift

/-! # ANNS IV.3.4. The coefficient in degree n+1 of a section multiplied by a local equation. -/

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

structure Split (d : Dilation C) where
  projection : ∀ t x,d.act 0 (d.act t x) = d.act 0 x
  axis : ∀ p : C,d.Axis p

theorem nonconstant_projection (s : d.Split) (p : C) (n : ℕ) (a : Stalk p.val) :
    d.coefficient p (n+1) (d.coefficient p 0 a) = 0 := by
  obtain ⟨f,hf,_⟩ := a.property
  apply Subtype.ext
  rw [d.coefficient_apply (n+1) (d.constant_term hf.symm)]
  apply Filter.Germ.coe_eq.mpr
  filter_upwards with y
  change coeff (n+1) (fun t => f (d.act 0 (d.act t y))) = 0
  simp only [s.projection,coeff]
  simp [iteratedDeriv_succ']

theorem linear_shift (u : d.Axis p) (n : ℕ) (a : Stalk p.val) :
    d.coefficient p (n+1) (u.w*a) = u.w * d.coefficient p n a := by
  obtain ⟨f,hf,h⟩ := a.property
  have t : (u.w * a).val = ↑(fun y => u.f y * f y) := by
    change u.w.val * a.val = _
    rw [u.represents,← hf]
    rfl
  apply Subtype.ext
  change (d.coefficient p (n+1) (u.w*a)).val = u.w.val * (d.coefficient p n a).val
  rw [d.coefficient_apply (n+1) t,d.coefficient_apply n hf.symm,u.represents]
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton] at h ⊢
  filter_upwards [u.linear,(d.center_tendsto p).eventually h] with y hy h'
  change coeff (n+1) (fun z => u.f (d.act z y) * f (d.act z y)) =
    u.f y * coeff n (fun z => f (d.act z y))
  simp_rw [hy]
  exact shift_scaled (d.line (x:=y) h') n (u.f y)

end Dilation
end
end ANNS.ChapterIV.JetTopology
