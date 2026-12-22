module

public import ANNSUedaBridge.HermanEdgeInverse

/-! # ANNS III.3.11. The nonlinear correction preserves both vertical localizations. -/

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
theorem Edges.charge (a : Edges A d M F) (b : Edges A d M G) (m : M ≤ 1/8)
    {n : ℕ} (u : Edges A d (charges M n) U)
    (v : BoundedWaves A (3 * charges M n) V) :
    Edges A d (charges M (n+1)) (F*V + -(G*U)) := by
  have w := u.free
  obtain ⟨P,Q,p,q,rfl⟩ := a
  obtain ⟨S,T,l,t,rfl⟩ := b
  have one {X Y : ℂ → ℂ} (h : Source A (M/2) X) (k : Source A (M/2) Y) (c : ℝ) :
      Source A (charges M (n+1) / 2) (X*vertical (-c) V + -(Y*vertical (-c) U)) := by
    apply ((h.mul (vertical_bounded v _)).add (k.mul (vertical_bounded w _)).neg).weaken
    rw [show charges M (n+1) = charges M n / 2 by unfold charges;ring]
    linarith only [mul_le_mul_of_nonneg_right m w.nonneg]
  refine ⟨_,_,one p l (-d),one q t d,?_⟩
  rw [edge_identity,edge_identity]
  ring
end Herman
end
end ANNS.ChapterIII.Dynamics
