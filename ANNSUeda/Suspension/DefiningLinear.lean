module

public import ANNSUeda.Suspension.LinearCoordinate

/-! # ANNS IV.7. Linearization by actual regular defining functions in the given normal class. -/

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
variable (b : Germ)

theorem transformed_transverse (i : ℂ) (x : S.Surface) (hx : x ∈ S.center)
    (hi : x ∈ S.localPatch b i) :
    deriv (fun t => S.transformed b i (S.point ((S.chart i x).1,t)))
      (S.chart i x).2 ≠ 0 := by
  have hp := (S.chart i).map_source hi.1
  have h : (fun t => S.transformed b i (S.point ((S.chart i x).1,t))) =ᶠ[𝓝 (S.chart i x).2] b.e := by
    have ht : ContinuousAt (fun t : ℂ => ((S.chart i x).1,t)) (S.chart i x).2 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [ht ((S.open_box i).mem_nhds hp)] with t hh
    exact congrArg b.e (S.wcoord_point hh)
  rw [h.deriv_eq,(S.chart_center hi.1).mp hx]
  exact b.nonzero

def linearCover (h : S.LinLaw b) : Cover S.center ℂ (⋃ i, S.localPatch b i) where
  ambient_isOpen := isOpen_iUnion (S.localPatch_open b)
  domain := S.localPatch b
  isOpen := S.localPatch_open b
  subordinate := subset_iUnion _
  covers x hx := by
    obtain ⟨i,hi⟩ := S.chart_cover x
    exact mem_iUnion.mpr ⟨i,S.localPatch_center b i h hx hi⟩
  coord := S.transformed b
  holomorphic := S.transformed_hol b
  zero_iff := S.transformed_zero b
  generates i x hx := by
    have hc := S.smooth.reduced S.compact.isClosed
    refine Ueda.Oka.generates_of_transverse_derivative S.center hc _ (S.localPatch_open b i)
      (S.transformed b i) (S.transformed_hol b i)
      (fun _ hy => (S.transformed_zero b i _ hy.2).mpr hy.1)
      x hx.1 hx.2 (S.chart i) hx.2.1 (fun _ hy => (S.point_hol hy.1).contMDiffWithinAt)
      (S.transformed_transverse b i x hx.1 hx.2)

def exactSystem (h : S.LinLaw b) (hu : ‖S.μ‖ = 1) :
    System S.center ℂ (⋃ i, S.localPatch b i) where
  toCover := S.linearCover b h
  transition := (S.system hu).transition
  locally_constant i j :=
    ((S.system hu).locally_constant i j).comp_continuous
      (continuous_inclusion (inter_subset_inter inter_subset_left inter_subset_left))
  unit_norm _ _ _ hx := (S.system hu).unit_norm _ _ _ ⟨hx.1.1,hx.2.1⟩
  cocycle _ _ _ _ hx := (S.system hu).cocycle _ _ _ _ ⟨⟨hx.1.1.1,hx.1.2.1⟩,hx.2.1⟩

theorem exact_linear (h : S.LinLaw b) (hu : ‖S.μ‖ = 1) :
    (S.exactSystem b h hu).Linear :=
  fun _ _ _ hx => S.transformed_linear b hx.1 hx.2

theorem linearizes (hu : ‖S.μ‖ = 1) (l : S.germ.Linearizable) :
    (S.system hu).Linearizes := by
  obtain ⟨d,_,h⟩ := l
  have hl := S.exact_linear d h hu
  obtain ⟨t,⟨F⟩⟩ := Gauge.exists_change S.smooth S.compact (S.order hu) (hl.order 1)
  exact ⟨t,inferInstance,_,F.system,F.left,rfl,F.aligned,F.linear hl⟩

theorem unitary_linearization_iff (hu : ‖S.μ‖ = 1) :
    (S.system hu).Linearizes ↔ S.germ.Linearizable :=
  ⟨S.linearizable_of_linearizes hu,S.linearizes hu⟩

end Data

end
end ANNS.ChapterIV.Suspension
