module

public import ANNS.ChapterIII.PrimitiveCurveChart

/-! # ANNS III.2.178. Overlaps of primitive coordinates are locally translations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation

variable {A : Atlas X} {b : A.Pure 1} (e : (Tangent.canonical b).data.Frame ⊤)

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open ANNS.ChapterIII.Hypersurface (plane)
open Function
variable {i j x : X} {f : X → ℂ} {z : ℂ}


open Metric

namespace Primitive

variable {e} (u v : Primitive e)

theorem at_coord {z : ℂ} (hz : z ∈ (chart b i).target)
    (hu : (chart b i).symm z ∈ u.c.source) :
    HasDerivAt (u.c ∘ (chart b i).symm) (coeff e i ((chart b i).symm z)) z := by
  have h := u.reads _ hu i ((chart b i).map_target hz)
  rwa [(chart b i).right_inv hz] at h

theorem in_coord (hi : x ∈ (chart b i).source) (hu : x ∈ u.c.source) :
    AnalyticAt ℂ (u.c ∘ (chart b i).symm) (chart b i x) := by
  let S := (chart b i).target ∩ (chart b i).symm ⁻¹' u.c.source
  have hs : S ∈ 𝓝 (chart b i x) := inter_mem
    ((chart b i).open_target.mem_nhds ((chart b i).map_source hi))
    ((chart b i).tendsto_symm hi (u.c.open_source.mem_nhds hu))
  exact DifferentiableOn.analyticAt (s:=S) (fun _ hz =>
    (u.at_coord hz.1 hz.2).differentiableAt.differentiableWithinAt) hs

theorem good (hx : x ∈ u.c.source) : A.Good u.c x :=
  (good_chart_iff (center b x)).mpr (u.in_coord (center b x) hx)

theorem difference (hu : x ∈ u.c.source) (hv : x ∈ v.c.source) :
    ∀ᶠ y in 𝓝 x, u.c y - v.c y = u.c x - v.c x := by
  let c := chart b x
  let S := u.c.source ∩ v.c.source
  have hx := center b x
  have hs : S ∈ 𝓝 x := (u.c.open_source.inter v.c.open_source).mem_nhds ⟨hu,hv⟩
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (c.open_target.mem_nhds (c.map_source hx)) (c.tendsto_symm hx hs))
  let D := fun z => u.c (c.symm z) - v.c (c.symm z)
  have hd (z : ℂ) (hz : z ∈ ball (c x) r) : HasDerivAt D 0 z := by
    obtain ⟨h,hu',hv'⟩ := ha hz
    exact sub_self (coeff e x (c.symm z)) ▸ (u.at_coord h hu').sub (v.at_coord h hv')
  have hc (z : ℂ) (hz : z ∈ ball (c x) r) := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (c x) r).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv) hz (mem_ball_self hr)
  filter_upwards [c.open_source.mem_nhds hx,
    (c.continuousAt hx).preimage_mem_nhds (ball_mem_nhds _ hr)] with y hy h
  have he := hc (c y) h
  dsimp only [D] at he
  rwa [c.left_inv hy,c.left_inv hx] at he

end Primitive

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
