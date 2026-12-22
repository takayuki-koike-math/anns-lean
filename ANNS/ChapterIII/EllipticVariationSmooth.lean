module

public import ANNS.ChapterIII.EllipticVariationGlue

/-! # ANNS Exercise III.1. The glued vector field is smooth in every holomorphic frame -/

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

attribute [local instance] charts
variable {K : Set Total} (P : Weights K) (c : ℂ)

open Bidegree

theorem piece_smooth (a : TX.data.Display) (i : P.Index) (j : Fin 2)
    {z : H a.dim} (hz : z ∈ a.domain) :
    ContDiffAt ℝ ∞ (fun w => (P.weight i (a.e.symm w) : ℂ) *
      a.frame.read (a.e.symm w) (localField (P.chart i) c (a.e.symm w)) j) z := by
  by_cases hm : a.e.symm z ∈ TX.data.U (P.chart i)
  · have h := TX.data.good_write (i:=P.chart i) (f:=fun _ => ![c,0]) hm
      (show surface.Good (fun _ => ![c,0]) (a.e.symm z) from analyticAt_const)
    have e := a.analytic hz ((Atlas.good_pi.mp
      ((a.frame.good_iff (a.valid (a.from_domain hz))).mp h)) j)
    have d := Hodge.smooth_on_chart pure (f:=P.weight i) (P.weight i).contMDiff
      (c:=a.e) a.admitted hz.1
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z d).mul
      (e.restrictScalars (𝕜:=ℝ)).contDiffAt
  apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
  have h := notMem_tsupport_iff_eventuallyEq.mp
    (show a.e.symm z ∉ tsupport (P.weight i) from fun h => hm (P.subordinate i h))
  filter_upwards [(a.e.continuousAt_symm hz.1).eventually h] with w hw
  simp [hw]

theorem glue_smooth (a : TX.data.Display) (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun w => a.frame.read (a.e.symm w) (glue P c (a.e.symm w)) j)
      a.domain := by
  simp only [glue,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  intro z hz
  exact (ContDiffAt.sum fun i _ => piece_smooth P c a i j hz).contDiffWithinAt

theorem smooth_section (U : Opens Total) :
    TX.data.IsSmoothSection U (fun x => glue P c x.val) := by
  intro a
  refine ⟨fun j => ofSmooth _ (glue_smooth P c a.val j),fun x hx j => ?_⟩
  rw [(ofSmooth_eq _ (glue_smooth P c a.val j) (a.val.to_domain hx)).eq_of_nhds,
    a.val.e.left_inv (a.val.source hx)]

end ANNS.ChapterIII.EllipticVariation
