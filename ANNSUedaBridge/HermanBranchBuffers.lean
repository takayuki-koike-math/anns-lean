module

public import ANNSUedaBridge.HermanBranchDomains

/-! # ANNS III.3.11. Interior disks for the two inverse charts. -/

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
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem outerBands_clear (h : z ∈ outerBands d) : clearOfCuts d z := by
  rcases h with h|h
  · exact Or.inl (by linarith)
  exact Or.inr (by linarith)

theorem straight_interior (h : z ∈ straightRegion A d) :
    z ∈ wallInterior A d ∧ z+1 ∈ wallInterior A d := by
  obtain ⟨i,j,w⟩ := h
  have t : |z.im| ≤ d-2 ∨ d+3 ≤ |z.im| ∨ z.re-A ≤ -3 := by
    rcases w with (p|p)|p
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    exact Or.inr (Or.inr p.le)
  simp only [wallInterior,mem_ofPred,add_re,one_re,add_im,one_im,add_zero]
  constructor <;> refine ⟨by linarith,by linarith,?_⟩ <;>
    exact t.imp_right (Or.imp_right fun e => by linarith)

theorem crossing_interior (a : 1 < A) (h : z ∈ crossingRegion A d) :
    z ∈ wallInterior A d ∧ z+1-A ∈ wallInterior A d ∧ clearOfCuts d (z+1-A) := by
  obtain ⟨i,j,w⟩ := h
  have t : |z.im| ≤ d-2 ∨ d+3 ≤ |z.im| := by
    rcases w with p|p
    · exact Or.inl (by linarith)
    exact Or.inr (by linarith)
  have l : (z+1-A).im = z.im := by simp
  refine ⟨⟨by linarith,by linarith,t.imp_right Or.inl⟩,?_,?_⟩
  · rw [wallInterior,mem_ofPred,l,sub_re,add_re,ofReal_re,one_re]
    exact ⟨by linarith,by linarith,t.imp_right Or.inl⟩
  rw [clearOfCuts,l]
  exact outerBands_clear w
end Herman
end
end ANNS.ChapterIII.Dynamics
