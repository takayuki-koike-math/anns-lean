module

public import Oka.SphereAtlas

/-! Analytic representatives in each coordinate and Liouville's theorem on the sphere. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveLine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf


variable {U : Opens Sphere}

def chartFun (b : Bool) (s : Coeff O.R U) (z : ℂ) : ℂ :=
  functionOfSection whole U (E := ℂ) s (param b z)

theorem chartFun_eq (b : Bool) (s : Coeff O.R U) (z : ℂ) (h : phi b z ∈ U) :
    chartFun b s z = O.ev ⟨phi b z,h⟩ s :=
  functionOfSection_value whole U (E := ℂ) s ⟨phi b z,h⟩

theorem chartFun_analytic (b : Bool) (s : Coeff O.R U) (z : ℂ) (h : phi b z ∈ U) :
    AnalyticAt ℂ (chartFun b s) z := by
  have ht := in_coordinates (chart_source b (phi b z) (phi_mem b z))
    (holNear_section whole U (E := ℂ) s _ ⟨_,h,rfl⟩)
  rw [chart_center] at ht
  change AnalyticAt ℂ (chartFun b s) ((patch b).symm (param b z)) at ht
  rwa [read_param] at ht

theorem chart_section (b : Bool) (f : ℂ → ℂ) (h : U ≤ V b)
    (hf : ∀ z, phi b z ∈ U → AnalyticAt ℂ f z) :
    ∃ s : Coeff O.R U, ∀ x : U, O.ev x s = f (coord b ⟨x.val,h x.property⟩) := by
  let e := chartAt ℂ (param b 0)
  have H : ∀ p ∈ ambientOpen whole U, HolNear ℂ (fun x => f (e x)) p := by
    rintro _ ⟨x,hx,rfl⟩
    apply from_coordinates (chart_source b x (h hx))
    rw [chart_center]
    apply hf
    change phi b (coord b ⟨x,h hx⟩) ∈ U
    rwa [phi_coord]
  refine ⟨sectionOfNear whole U (E := ℂ) _ H,fun x => ?_⟩
  change f (chartAt ℂ (param b 0) x.val.val) = _
  rw [chart_center]
  rfl

theorem chart_constant (s : O.Global) (b : Bool) (z w : ℂ) :
    O.val s (phi b z) = O.val s (phi b w) := by
  have h : Differentiable ℂ (O.val s ∘ phi b) := by
    have he : O.val s ∘ phi b = chartFun (U := ⊤) b s :=
      funext fun z => (chartFun_eq b s z trivial).symm
    rw [he]
    exact fun x => (chartFun_analytic b s x trivial).differentiableAt
  exact h.apply_eq_apply_of_bounded
    ((isCompact_range (O.continuous s)).isBounded.subset (range_comp_subset_range _ _)) z w

theorem value_constant (s : O.Global) (x : Sphere) :
    O.val s x = O.val s (phi false 0) := by
  have h : x ∈ V false ⊔ V true := by rw [affine_cover]; trivial
  rcases h with h|h
  · obtain ⟨z,rfl⟩ := (mem_iff false x).mp h
    exact chart_constant s false z 0
  · obtain ⟨z,rfl⟩ := (mem_iff true x).mp h
    have he : phi true 1 = phi false 1 :=
      Subtype.ext ((param_true _ one_ne_zero).trans (congrArg _ inv_one))
    rw [chart_constant s true z 1,he]
    exact chart_constant s false 1 0

theorem global_constant (s : O.Global) (x y : Sphere) : O.val s x = O.val s y :=
  (value_constant s x).trans (value_constant s y).symm

end Oka.Grauert.ProjectiveLine
