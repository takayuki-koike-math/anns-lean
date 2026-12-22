module

public import ANNSUedaBridge.HermanEdgeSum

/-! # ANNS III.3.11. A uniform right inverse with a bounded Fourier expansion for the other derivative. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization Complex
open scoped ComplexConjugate
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
theorem Edges.solve (a : Edges A d M F) (l : 0 < A) :
    ∃ G J, BoundedWaves A (3*M) G ∧ Response A M F G J := by
  obtain ⟨P,Q,p,q,rfl⟩ := a
  obtain ⟨_,_,w,t⟩ := source_inverse l p
  obtain ⟨_,_,v,u⟩ := source_inverse l q
  exact ⟨_,_,((vertical_bounded w (-d)).add (vertical_bounded v d)).weaken (by linarith),
    (response_add (vertical_response t (-d)) (vertical_response u d)).mono (by linarith)⟩

theorem vertical_product (d : ℝ) (F U : ℂ → ℂ) :
    vertical d (F * vertical (-d) U) = vertical d F * U := by
  ext1 z
  simp [vertical,neg_mul,← sub_eq_add_neg]

theorem edge_identity (d : ℝ) (F U G V : ℂ → ℂ) :
    vertical d (F * vertical (-d) V + -(G * vertical (-d) U)) =
    vertical d F * V + -(vertical d G * U) := by
  rw [← vertical_product,← vertical_product]
  rfl
end Herman
end
end ANNS.ChapterIII.Dynamics
