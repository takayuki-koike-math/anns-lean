module

public import Oka.SphereFunctions
public import Oka.LaurentNegative
public import Oka.MayerVietorisOne
public import Oka.AtlasCoherence

/-! Solving the additive Cousin problem on the two standard affine opens. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveLine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf


abbrev cross : Opens Sphere := V false ⊓ V true

theorem phi_cross (z : ℂ) : phi false z ∈ cross ↔ z ≠ 0 :=
  ⟨fun h => (overlap false z).mp h.2,fun h =>
    ⟨phi_mem false z,(overlap false z).mpr h⟩⟩

theorem split_section (s : Coeff O.R cross) :
    ∃ (a : Coeff O.R (V false)) (b : Coeff O.R (V true)),
      ρ O.R inf_le_left a - ρ O.R inf_le_right b = s := by
  have hf : Laurent.OnPunctured (chartFun false s) :=
    fun z hz => chartFun_analytic false s z ((phi_cross z).mpr hz)
  obtain ⟨g,h,hg,hh,_,he⟩ := Laurent.split hf
  obtain ⟨a,ha⟩ := chart_section false g le_rfl fun z _ => hg z
  obtain ⟨b,hb⟩ := chart_section true (-h) le_rfl fun z _ => (hh z).neg
  refine ⟨a,b,O.ext ?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨z,rfl⟩ := (mem_iff false x).mp hx.1
  have hz := (phi_cross z).mp hx
  have hi : coord true ⟨phi false z,hx.2⟩ = z⁻¹ := by
    change (patch true).symm (param false z) = z⁻¹
    rw [← flip_param false z hz]
    exact read_param true _
  rw [map_sub,O.res,O.res,ha,hb,coord_phi,hi,Pi.neg_apply,sub_neg_eq_add,
    ← he z hz,chartFun_eq false s z hx]

theorem splits : Resolution.Splits O.unit (V false) (V true) := by
  intro s
  obtain ⟨a,b,h⟩ := split_section s
  exact ⟨a,b,h⟩

theorem sheaf_exact (J : InjectiveResolution O.unit) : Resolution.ExactOn J ⊤ 0 := by
  have h (b : Bool) := Resolution.exactOn J 0
    ((affine_stein b).acyclic sphere_atlas.coherent 1 (by decide))
  have e := Resolution.exact_one J (h false) (h true) splits
  rwa [affine_cover] at e

end Oka.Grauert.ProjectiveLine
