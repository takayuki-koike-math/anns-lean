module

public import ANNS.ChapterIII.EllipticVariationDomain

/-! # ANNS Exercise III.1. Local charts in period coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function Metric TopologicalSpace
open scoped Classical Topology ContDiff
namespace ANNS.ChapterIII.EllipticVariation

open ComplexGeometry ComplexTangent ANNS
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

variable {u v : Pair} {t z : ℂ}

variable {x y w : Total} {p q : Torus} {a : H 2}

def coords (p : Torus) : OpenPartialHomeomorph Total (H 2) :=
  ((OpenPartialHomeomorph.refl (↥base)).prod (cover.chart p)).trans pack

theorem coord_mem (x : Total) : x ∈ (coords x.2).source :=
  ⟨⟨trivial,cover.mem_chart_source x.2⟩,trivial⟩

theorem coord_iff : x ∈ (coords p).source ↔ x.2 ∈ (cover.chart p).source :=
  ⟨fun h => h.1.2,fun h => ⟨⟨trivial,h⟩,trivial⟩⟩

theorem coord_apply (p : Torus) (x : Total) :
    coords p x = ![(x.1 : ℂ),value x.1 (cover.chart p x.2)] := rfl

def lift (a : H 2) : Total := (asBase (a 0),π (coeff (a 0) (a 1)))

theorem coord_symm (p : Torus) : (coords p).symm = (lift : H 2 → Total) := by
  funext z
  change (asBase _, (cover.chart p).symm (coeff _ _)) = _
  simp only [AdditiveCovering.chart,cover.liftChart_symm,lift,π]

theorem chart_left (h : q ∈ (cover.chart p).source) : π (cover.chart p q) = q := by
  have e := (cover.chart p).left_inv h
  simpa only [AdditiveCovering.chart,cover.liftChart_symm] using e

def correction (p : Torus) (u : Pair) := cover.chart p (π u) - u

theorem change_real (h : π u ∈ (cover.chart p).source) :
    (cover.chart p) ∘ π =ᶠ[𝓝 u] fun v => v + correction p u := by
  let S := π ⁻¹' (cover.chart p).source
  have hc : ContinuousOn (cover.chart p ∘ π) S :=
    (cover.chart p).continuousOn.comp cover.local_homeomorph.continuous.continuousOn
      (mapsTo_preimage _ _)
  exact cover.lift_eventually_translation
    ((cover.chart p).open_source.preimage cover.local_homeomorph.continuous)
    hc (fun _ hv => chart_left hv) h

theorem in_base (p : Torus) (x : Total) : (coords p x) 0 ∈ base := x.1.property

theorem coeff_at (p : Torus) (x : Total) :
    coeff ((coords p x) 0) ((coords p x) 1) = cover.chart p x.2 :=
  coeff_value x.1.property _

theorem coeff_continuous (h : a 0 ∈ base) :
    ContinuousAt (fun y : H 2 => coeff (y 0) (y 1)) a :=
  ((continuousAt_snd.comp
    (pack.continuousAt_symm (show a ∈ pack.target from h))))

end ANNS.ChapterIII.EllipticVariation
