module

public import ANNSUedaBridge.CollarScale

/-! # ANNS III.3.12. Möbius projection to a plane with two punctures. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}


def ratio (A : ℝ) (z : ℂ) := z/(z-node A)
def project (A : ℝ) (v : ℂ) := node A * deck A v / (deck A v - 1)

theorem ratio_ne (hz : z ≠ 0) (hu : z ≠ node A) : ratio A z ≠ 0 :=
  div_ne_zero hz (sub_ne_zero.mpr hu)

theorem project_formula (hA : 0 < A) (h : deck A v ≠ 1) :
    project A v ≠ 0 ∧ project A v ≠ node A ∧ ratio A (project A v) = deck A v := by
  have h₁ := node_ne hA
  have h₂ := sub_ne_zero.mpr h
  have h₃ : project A v - node A = node A / (deck A v-1) := by
    rw [project]
    field_simp
    ring
  refine ⟨div_ne_zero (mul_ne_zero h₁ (deck_ne _ _)) h₂,sub_ne_zero.mp (by
    rw [h₃]; exact div_ne_zero h₁ h₂),?_⟩
  rw [ratio,h₃,project]
  field_simp

theorem project_value (hA : 0 < A) (hu : z ≠ node A) (e : deck A v = ratio A z) :
    deck A v ≠ 1 ∧ project A v = z := by
  have hn := node_ne hA
  have hp := sub_ne_zero.mpr hu
  have ht : deck A v - 1 = node A/(z-node A) := by
    rw [e,ratio]
    field_simp
    ring
  refine ⟨sub_ne_zero.mp (by rw [ht]; exact div_ne_zero hn hp),?_⟩
  rw [project,ht,e,ratio]
  field_simp

theorem projected_gap (hz : z ≠ 0) (hu : z ≠ node A) (e : deck A v = ratio A z) :
    deck A (-v) - 1 = -node A / z := by
  rw [show -v = 0-v by abel,deck_sub,e,deck,zero_div,spiral_zero,ratio]
  have h := sub_ne_zero.mpr hu
  field_simp
  ring

end Renormalization
end
end ANNS.ChapterIII.Dynamics
