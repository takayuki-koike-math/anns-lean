module

public import ANNS.ChapterIII.EllipticVariationFiber
public import ANNS.ChapterIII.EllipticVariationLocal

/-! # ANNS Exercise III.1. A hypothetical horizontal lift gives a quasi-periodic entire function -/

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

variable (s : ∀ x, TX.V x) (c : ℂ)

def vertical (z : ℂ) : ℂ :=
  TX.data.read (fiber z) (fiber z) (s (fiber z)) 1 -
    (correction (fiber z).2 (pair z) 1 : ℂ) * c

theorem vertical_change (h : fiber z ∈ (coords y.2).source)
    (l : push (fiber z) (s (fiber z)) = direction c center) :
    vertical s c z = TX.data.read y (fiber z) (s (fiber z)) 1 -
      (correction y.2 (pair z) 1 : ℂ) * c := by
  have e : correction y.2 (pair z) =
      offset (fiber z).2 y.2 (fiber z) + correction (fiber z).2 (pair z) := by
    unfold offset correction
    rw [show (fiber z).2 = π (pair z) from rfl]
    abel
  unfold vertical
  rw [read_change (y:=fiber z) (w:=y) (coord_mem _) h,shift_second,e,Pi.add_apply,
    Complex.ofReal_add,(horizontal (y:=fiber z) (coord_mem _) _).mp l]
  ring

theorem vertical_period : PeriodRule c (vertical s c) := by
  intro z k hk
  unfold vertical
  rw [fiber_period z k hk,correction_period _ _ k hk,Pi.sub_apply,Complex.ofReal_sub]
  ring

theorem vertical_analytic
    (d : ∀ z,TX.data.Good s (fiber z))
    (l : ∀ z,push (fiber z) (s (fiber z)) = direction c center)
    (z : ℂ) : AnalyticAt ℂ (vertical s c) z := by
  let y := fiber z
  let f := fun x : Total => TX.data.read y x (s x)
  have hg : surface.Good f (fiber z) := (TX.data.good_iff (i:=y) (coord_mem y)).mp (d z)
  have h : AnalyticAt ℂ (fun w => f (fiber w) 1) z :=
    (analyticAt_pi_iff.mp (fiber_good hg)) 1
  apply (h.sub (analyticAt_const (v:=(correction y.2 (pair z) 1 : ℂ) * c))).congr
  filter_upwards [correction_constant (coord_mem y),fiber_continuous.continuousAt.eventually
    ((coords y.2).open_source.eventually_mem (coord_mem y))] with w hw hy
  rw [vertical_change s c (y:=y) hy (l w),hw]
  rfl

end ANNS.ChapterIII.EllipticVariation
