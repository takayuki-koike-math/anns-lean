module

public import ANNSUedaBridge.AffineCompact
public import ANNS.ChapterIII.StrictChartSmooth
public import ANNS.ChapterIII.PluriharmonicSmooth

/-! # ANNS V.4.10. First order growth in the reciprocal fiber coordinate. -/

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


variable {D : Bundle A B J} {i j : J} {x : X} {y : Y}
namespace Gauge
variable (p : Gauge D)

theorem smooth : B.RealCOn ∞ p.ψ (range p.center)ᶜ := by
  intro y hy
  obtain ⟨i,hi⟩ := D.covers (D.π y)
  have hu : B.PluriharmonicOn (p.q i) (D.π ⁻¹' (D.U i : Set X)) := fun _ h => p.pluri h
  have hc := hu.smooth ((D.U i).isOpen.preimage D.reg.continuous)
    (B.admits_chart y) (B.mem y) hi
  have hn : (p.q i ∘ (B.chart y).e.symm) ((B.chart y).e y) ≠ 0 := by
    rw [comp_apply,(B.chart y).e.left_inv (B.mem y)]
    intro h
    apply hy
    rw [← p.graph]
    change p.ψ y = 0
    rw [p.local_value hi,h,norm_zero]
  apply (hc.norm ℝ hn).congr_of_eventuallyEq
  exact (p.local_eq hi).comp_tendsto ((B.chart y).e.tendsto_symm (B.mem y))

theorem distance (hi : D.π y ∈ D.U i) : |p.ψ y - ‖D.w i y‖| ≤ ‖p.h i (D.π y)‖ := by
  rw [p.local_value hi]
  exact (abs_norm_sub_norm_le _ _).trans_eq (by simp [q])

/-- Uniform on every member of one finite shrinking. In fact the difference
from the reciprocal norm is bounded, a stronger statement than comparability. -/
theorem scale [CompactSpace X] (S : Panels D) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : S.Index, ∀ z : Y, D.π z ∈ S.patch i →
      let w := D.w (S.tag i) z
      |p.ψ z - ‖w‖| ≤ C ∧
      (2*C ≤ p.ψ z ∨ 2*C ≤ ‖w‖ →
        w ≠ 0 ∧ ‖w⁻¹‖⁻¹ / 2 ≤ p.ψ z ∧ p.ψ z ≤ 2 * ‖w⁻¹‖⁻¹) := by
  obtain ⟨C,hC,h⟩ := p.bounded S
  refine ⟨C,hC,fun i z hz => ?_⟩
  have e := (p.distance (S.inside i hz)).trans (h i _ (subset_closure hz))
  refine ⟨e,?_⟩
  rw [norm_inv,inv_inv]
  obtain ⟨h₁,h₂⟩ := abs_le.mp e
  intro he
  have hp : 0 < ‖D.w (S.tag i) z‖ := by rcases he with a|a <;> linarith
  exact ⟨norm_pos_iff.mp hp,by rcases he with a|a <;> linarith,
    by rcases he with a|a <;> linarith⟩

end Gauge

end
end ANNS.ChapterV.Affine
