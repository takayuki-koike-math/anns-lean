module

public import ANNSUedaBridge.AffineModel

/-! # ANNS V.4.10. Gluing an individual correction without a loss of derivatives. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

variable {D : Bundle A B J} {p : Gauge D} {x t : X} {y : Y}
open Calculus
open scoped ComplexOrder
namespace Gauge
namespace Frame.Window
variable {S : Frame p x} (T : Window S)

def piece (y : Y) := if D.π y ∈ T.K then T.model y else p.Φ y

theorem formula (hy : D.π y ∈ T.K) : T.piece y = p.Φ y +
    QConvexity.Flatten.cut 0 (gap (p.q S.P.i) (T.test ∘ D.π) T.M y) := by
  rw [piece,ite_eq_left hy,model,localSum,blend,Pi.add_apply,comp_apply,
    (p.local_phi (S.here (T.inside hy))).eq_of_nhds]

theorem flat (ht : T.test (D.π y) ≤ 0) : T.piece y = p.Φ y := by
  by_cases hy : D.π y ∈ T.K
  · have h : gap (p.q S.P.i) (T.test ∘ D.π) T.M y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (step_pos T.nonneg).le
        (mul_nonpos_of_nonneg_of_nonpos
          (weight_pos (one_pos.trans_le (sq_pos (p.q S.P.i) y))).le ht)
    rw [T.formula hy,QConvexity.Flatten.flat h,add_zero]
  exact ite_eq_right hy

theorem interior_eq (hy : D.π y ∈ interior T.K) : T.piece =ᶠ[𝓝 y] T.model := by
  filter_upwards [D.reg.continuous.continuousAt.eventually
    (isOpen_interior.mem_nhds hy)] with z hz using ite_eq_left (interior_subset hz)

theorem outside [T2Space X] (hy : D.π y ∉ interior T.K) : T.piece =ᶠ[𝓝 y] p.Φ := by
  by_cases hh : D.π y ∈ T.K
  · have ht : T.test (D.π y) < 0 := T.boundary _ hh hy
    filter_upwards [(T.continuous_test (T.inside hh)).comp (D.reg.continuous.continuousAt)
      |>.eventually (Iio_mem_nhds ht)] with z hz using T.flat (le_of_lt hz)
  filter_upwards [D.reg.continuous.continuousAt.eventually
    (T.compact.isClosed.isOpen_compl.mem_nhds hh)] with z hz using ite_eq_right hz

theorem mild [T2Space X] (y : Y) : Mild B T.piece y := by
  by_cases hy : D.π y ∈ interior T.K
  · exact (T.on_chart (interior_subset hy)).1.congr (T.interior_eq hy).symm
  exact (p.mild y).congr (T.outside hy).symm

theorem active : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ y, D.π y ∈ U → (read B T.piece y).PosDef := by
  have h := (T.continuous_test S.mem).eventually (Ioi_mem_nhds
    (show 0 < T.test x by rw [T.test_center];exact one_pos))
  obtain ⟨U,hu,ho,hx⟩ := _root_.mem_nhds_iff.mp (inter_mem
    (isOpen_interior.mem_nhds T.center) h)
  refine ⟨U,ho,hx,fun y hy => ?_⟩
  obtain ⟨ha,hb⟩ := hu hy
  rw [read_congr (T.interior_eq ha)]
  exact (T.on_chart (interior_subset ha)).2 hb

end Frame.Window
end Gauge

end
end ANNS.ChapterV.Affine
