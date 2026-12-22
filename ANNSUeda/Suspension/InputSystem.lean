module

public import ANNSUeda.Suspension.CyclicMean

/-! # ANNS IV.7. Regular equations after a local change of the transverse coordinate. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

open SmoothCurve
variable (b : Germ) {a c : ℂ} {x : S.Surface} {n q : ℕ} {H : ℂ → ℂ}

def localInput (a : ℂ) := (S.chart a).source ∩ S.wcoord a ⁻¹' b.e.source

theorem localInput_open (a : ℂ) : IsOpen (S.localInput b a) :=
  (S.wcoord_hol a).continuousOn.isOpen_inter_preimage (S.chart a).open_source b.e.open_source

theorem input_hol (a : ℂ) :
    ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (S.transformed b a) (S.localInput b a) :=
  fun y h => ((b.regular _ h.2).contDiffAt.contMDiffAt.comp y
    ((S.wcoord_hol a).contMDiffAt ((S.chart a).open_source.mem_nhds h.1))).contMDiffWithinAt

theorem input_zero (a : ℂ) (x : S.Surface) (h : x ∈ S.localInput b a) :
    S.transformed b a x = 0 ↔ x ∈ S.center :=
  (b.zero_iff h.2).trans (S.chart_center h.1).symm

theorem input_near (ha : x ∈ (S.chart a).source) (hx : x ∈ S.center) :
    x ∈ S.localInput b a := by
  refine ⟨ha,show S.wcoord a x ∈ b.e.source from ?_⟩
  rw [show S.wcoord a x = 0 from (S.chart_center ha).mp hx]
  exact b.zero

def inputSystem (hu : ‖S.μ‖ = 1) : System S.center ℂ univ where
  ambient_isOpen := isOpen_univ
  domain := S.localInput b
  isOpen := S.localInput_open b
  subordinate _ := subset_univ _
  covers x hx := by
    obtain ⟨a,ha⟩ := S.chart_cover x
    exact mem_iUnion.mpr ⟨a,S.input_near b ha hx⟩
  coord := S.transformed b
  holomorphic := S.input_hol b
  zero_iff := S.input_zero b
  generates a x hx := by
    have hc := S.smooth.reduced S.compact.isClosed
    refine Ueda.Oka.generates_of_transverse_derivative S.center hc _ (S.localInput_open b a)
      (S.transformed b a) (S.input_hol b a)
      (fun _ hy => (S.input_zero b a _ hy.2).mpr hy.1)
      x hx.1 hx.2 (S.chart a) hx.2.1 (fun _ hy => (S.point_hol hy.1).contMDiffWithinAt) ?_
    have hp := (S.chart a).map_source hx.2.1
    have h : (fun t => S.transformed b a (S.point ((S.chart a x).1,t))) =ᶠ[𝓝 (S.chart a x).2] b.e := by
      have ht : ContinuousAt (fun t : ℂ => ((S.chart a x).1,t)) (S.chart a x).2 :=
        continuousAt_const.prodMk continuousAt_id
      filter_upwards [ht ((S.open_box a).mem_nhds hp)] with t hh
      exact congrArg b.e (S.wcoord_point hh)
    change deriv (fun t => S.transformed b a (S.point ((S.chart a x).1,t))) _ ≠ 0
    rw [h.deriv_eq,(S.chart_center hx.2.1).mp hx.1]
    exact b.nonzero
  transition := (S.system hu).transition
  locally_constant i j :=
    ((S.system hu).locally_constant i j).comp_continuous
      (continuous_inclusion (inter_subset_inter inter_subset_left inter_subset_left))
  unit_norm _ _ _ hx := (S.system hu).unit_norm _ _ _ ⟨hx.1.1,hx.2.1⟩
  cocycle _ _ _ _ hx := (S.system hu).cocycle _ _ _ _ ⟨⟨hx.1.1.1,hx.1.2.1⟩,hx.2.1⟩

end Data

end
end ANNS.ChapterIV.Suspension
