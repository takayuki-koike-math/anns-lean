module

public import ANNS.ChapterIII.EllipticVariationTangent
public import ANNS.ChapterIII.EllipticVariationObstruction

/-! # ANNS Exercise III.1. The central fiber with periods one and i -/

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

open AnalyticGeometry.Adjunction HolBundle HolBundle.Presentation
open scoped Manifold

def fiber (z : ℂ) : Total := (center,π (pair z))

theorem pair_continuous : Continuous pair := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simp [pair] <;> fun_prop

theorem fiber_continuous : Continuous fiber := by
  exact continuous_const.prodMk (cover.local_homeomorph.continuous.comp pair_continuous)

theorem fiber_period (z : ℂ) (k : Pair) (hk : π k = 0) :
    fiber (z + value Complex.I k) = fiber z := by
  simp [fiber,pair_add,pair_value,hk]

theorem correction_period (p : Torus) (z : ℂ) (k : Pair) (hk : π k = 0) :
    correction p (pair (z + value Complex.I k)) = correction p (pair z) - k := by
  simp only [correction,pair_add,pair_value,map_add,hk,add_zero]
  abel

theorem correction_constant (hp : fiber z ∈ (coords p).source) :
    ∀ᶠ w in 𝓝 z, correction p (pair w) = correction p (pair z) := by
  filter_upwards [pair_continuous.continuousAt.eventually (change_real (p:=p) (u:=pair z)
    (coord_iff.mp hp))] with w hw
  exact sub_eq_iff_eq_add.mpr (hw.trans (add_comm _ _))

theorem fiber_coordinates (hp : fiber z ∈ (coords p).source) :
    AnalyticAt ℂ (coords p ∘ fiber) z := by
  let c := value Complex.I (correction p (pair z))
  have h : AnalyticAt ℂ (fun w : ℂ => ![Complex.I,w+c]) z := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact analyticAt_const
    exact analyticAt_id.add analyticAt_const
  apply h.congr
  filter_upwards [correction_constant hp] with w hw
  have he : w + c = value Complex.I (cover.chart p (π (pair w))) := by
    change w + value Complex.I (correction p (pair z)) = _
    rw [← hw,← value_pair w]
    rw [pair_value,← value_add]
    unfold correction
    congr 1
    abel
  rw [he]
  rfl

theorem fiber_good {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : Total → E}
    (hg : surface.Good g (fiber z)) : AnalyticAt ℂ (g ∘ fiber) z := by
  let a := coords (fiber z).2
  have hd : AnalyticAt ℂ (g ∘ a.symm) (a (fiber z)) := hg
  apply (hd.comp (f:=a ∘ fiber) (fiber_coordinates (z:=z) (coord_mem _))).congr
  filter_upwards [fiber_continuous.continuousAt.eventually
    (a.open_source.eventually_mem (coord_mem (fiber z)))] with w hw
  exact congrArg g (a.left_inv hw)

end ANNS.ChapterIII.EllipticVariation
