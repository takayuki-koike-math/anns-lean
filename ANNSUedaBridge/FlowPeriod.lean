module

public import ANNSUedaBridge.FlowWindow

/-! # ANNS V.3.6. A full period lies in U for all sufficiently small transverse points. -/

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


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open Metric Pseudoconvexity
namespace Data
variable (S : Data) {z w a : ℂ} {n m : ℕ} {U : Set S.Surface} {R L : ℝ}

def Row (z : ℂ) : Prop := z.im ∈ Icc 0 S.τ.im

theorem row_zero : S.Row 0 := by simpa [Row] using S.upper.le

theorem row_strip (hz : S.Row z) : z ∈ S.strip := S.contains hz.1 hz.2

theorem period_point (hz : S.Row z) : ∃ z' ∈ Horizontal.rect 0 S.τ.im,
    z'.im = z.im ∧ ∀ w ∈ S.f.source, S.point (z',w) = S.point (z,w) := by
  let n := ⌊z.re⌋
  have hn : (n:ℝ) ≤ z.re := Int.floor_le _
  have ht : z.re < (n:ℝ)+1 := Int.lt_floor_add_one _
  have e : (z-n).im = z.im := by simp
  have h' : S.Row (z-n) := by unfold Row; rw [e]; exact hz
  refine ⟨z-n,⟨?_,h'⟩,e,fun w hw =>
    (S.point_eq ⟨S.row_strip h',hw⟩ ⟨S.row_strip hz,hw⟩).mpr ⟨?_,.inl ⟨e,rfl⟩⟩⟩
  · simp only [Complex.sub_re,Complex.intCast_re,mem_Icc]
    constructor <;> linarith
  have h : S.base (n:ℂ) = 0 := by simpa using S.period n 0
  simp only [map_sub,h,sub_zero]

def Core (U : Set S.Surface) (R : ℝ) : Prop :=
  ∀ w : ℂ, ‖w‖ ≤ R → w ∈ S.f.source ∧ ∀ z, S.Row z → S.point (z,w) ∈ U

theorem core (ho : IsOpen U) (hc : S.center ⊆ U) :
    ∃ R : ℝ, 0 < R ∧ S.Core U R := by
  have h : ∀ᶠ w in 𝓝 (0:ℂ), ∀ z ∈ Horizontal.rect 0 S.τ.im, S.point (z,w) ∈ U := by
    apply tube (Horizontal.rect_compact 0 _)
    intro z hz
    have hw := S.middle (S.row_strip hz.2)
    have hq : ContinuousAt (fun p : ℂ × ℂ => S.point (p.2,p.1)) (0,z) :=
      (S.point_hol hw).continuousAt.comp (x := (0,z)) (f := @Prod.swap ℂ ℂ)
        continuous_swap.continuousAt
    exact hq.eventually (ho.mem_nhds (hc ((S.point_center hw).mpr rfl)))
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (S.f.open_source.mem_nhds S.germ.zero) h)
  refine ⟨R,hR,fun w hw => ?_⟩
  have ht := hsub (show w ∈ closedBall (0:ℂ) R by simpa [mem_closedBall] using hw)
  refine ⟨ht.1,fun z hz => ?_⟩
  obtain ⟨z',hz',_,he⟩ := S.period_point hz
  rw [← he w ht.1]
  exact ht.2 z' hz'

end Data

end
end ANNS.ChapterIV.Suspension
