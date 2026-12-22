module

public import ANNS.ChapterIII.EllipticVariationChart

/-! # ANNS Exercise III.1. The affine period changes and their derivatives -/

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

def shift (k : Pair) : H 2 →L[ℂ] H 2 :=
  ContinuousLinearMap.id ℂ _ +
    (ContinuousLinearMap.proj (0:Fin 2)).smulRight ![(0:ℂ),(k 1:ℂ)]

theorem shift_first (k : Pair) (a : H 2) : shift k a 0 = a 0 := by
  change a 0 + a 0 * (0:ℂ) = _
  simp

theorem shift_second (k : Pair) (a : H 2) :
    shift k a 1 = a 1 + a 0 * (k 1:ℂ) := rfl

def affine (k : Pair) (a : H 2) : H 2 := shift k a + ![(0:ℂ),(k 0:ℂ)]

theorem affine_at (k : Pair) (a : H 2) :
    affine k a = ![a 0,a 1 + value (a 0) k] := by
  funext i
  fin_cases i <;> simp [affine,shift_first,shift_second,value]
  ring

theorem affine_derivative (k : Pair) (a : H 2) :
    fderiv ℂ (affine k) a = shift k :=
  (((shift k).hasFDerivAt (x:=a)).add_const _).fderiv

theorem change_on_lift (h : a 0 ∈ base)
    (hs : π (coeff (a 0) (a 1)) ∈ (cover.chart p).source) :
    coords p ∘ lift =ᶠ[𝓝 a] affine (correction p (coeff (a 0) (a 1))) := by
  filter_upwards [(coeff_continuous h).eventually (change_real hs),
    (continuous_apply 0).continuousAt.eventually (base.isOpen.eventually_mem h)] with b hb h0
  change b 0 ∈ base at h0
  have eh : (asBase (b 0) : ℂ) = b 0 := by simp [asBase,h0]
  rw [comp_apply,coord_apply,affine_at]
  change ![(asBase (b 0):ℂ),value (asBase (b 0)) ((cover.chart p ∘ π) (coeff (b 0) (b 1)))] = _
  rw [hb,eh,value_add,value_coeff h0]

def offset (p q : Torus) (x : Total) : Pair := cover.chart q x.2 - cover.chart p x.2

theorem coord_change (hp : x ∈ (coords p).source) (hq : x ∈ (coords q).source) :
    coords q ∘ (coords p).symm =ᶠ[𝓝 (coords p x)] affine (offset p q x) := by
  have he : π (coeff ((coords p x) 0) ((coords p x) 1)) = x.2 := by
    rw [coeff_at,chart_left (coord_iff.mp hp)]
  rw [coord_symm]
  have ha := change_on_lift (p:=q) (in_base p x) (he.symm ▸ coord_iff.mp hq)
  rwa [correction,he,coeff_at] at ha

end ANNS.ChapterIII.EllipticVariation
