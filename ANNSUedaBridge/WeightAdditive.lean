module

public import ANNSUedaBridge.WeightGerms

/-! # ANNS IV.3.4. The homogeneous coefficients are additive homomorphisms on the stalk. -/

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

def atWeight (p : C) (n : ℕ) (a : Stalk p.val) : Stalk p.val :=
  asGerm p (d.weight n a.property.choose) (d.near_weight p n (by
    rw [← nhdsSet_singleton]
    exact a.property.choose_spec.2))

theorem atWeight_apply {a : Stalk p.val} (n : ℕ) (h : a.val = ↑f) :
    (d.atWeight p n a).val = ↑(d.weight n f) := by
  have hh := a.property.choose_spec.1.trans h
  apply Filter.Germ.coe_eq.mpr
  have t := Filter.Germ.coe_eq.mp hh
  have r (g : X → ℂ) (v : g =ᶠ[𝓝ˢ ({p.val} : Set X)] f) :
      d.weight n g =ᶠ[𝓝ˢ ({p.val} : Set X)] d.weight n f := by
    rw [nhdsSet_singleton] at v ⊢
    exact d.congr_weight p n v
  exact r _ t

theorem weight_add (p : C) (n : ℕ) (a b : Stalk p.val) :
    d.atWeight p n (a+b) = d.atWeight p n a + d.atWeight p n b := by
  obtain ⟨f,hf,af⟩ := a.property
  obtain ⟨g,hg,ag⟩ := b.property
  have e : (a+b).val = ↑(fun x => f x + g x) := by
    change a.val + b.val = _
    rw [← hf,← hg]
    rfl
  apply Subtype.ext
  change (d.atWeight p n (a+b)).val = (d.atWeight p n a).val + (d.atWeight p n b).val
  rw [d.atWeight_apply n e,d.atWeight_apply n hf.symm,d.atWeight_apply n hg.symm]
  symm
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton] at af ag ⊢
  have q : Tendsto (d.act 0) (𝓝 p.val) (𝓝 p.val) := by
    simpa only [d.fixed 0 p p.property] using ((d.parameter 0).continuousAt (x:=p.val)).tendsto
  filter_upwards [q.eventually af,q.eventually ag] with y a₁ a₂
  exact coeff_add (n:=n) (d.line (x:=y) a₁) (d.line (x:=y) a₂) EventuallyEq.rfl

def coefficient (p : C) (n : ℕ) : Stalk p.val →+ Stalk p.val where
  toFun := d.atWeight p n
  map_add' := d.weight_add p n
  map_zero' := by
    have q := d.weight_add p n 0 0
    rw [zero_add] at q
    exact (add_left_cancel (by rw [add_zero];exact q :
      d.atWeight p n 0 + 0 = d.atWeight p n 0 + d.atWeight p n 0)).symm

theorem coefficient_apply {a : Stalk p.val} (n : ℕ) (h : a.val = ↑f) :
    (d.coefficient p n a).val = ↑(d.weight n f) := d.atWeight_apply n h

end Dilation
end
end ANNS.ChapterIV.JetTopology
