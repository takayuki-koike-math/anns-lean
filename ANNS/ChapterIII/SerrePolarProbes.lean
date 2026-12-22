module

public import ANNS.ChapterIII.SerreFiniteNets

/-! # ANNS III.2.132. Finite evaluations control the polar inclusion. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5500
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {E : Type} [AddCommGroup E] [Module ℂ E]

variable {p q : Seminorm ℂ E}

/-- Uniform control on finitely many tests controls the whole q-unit ball. -/
theorem FiniteNets.probes (d : FiniteNets p q) (h : p ≤ q) {ε : ℝ} (e : 0 < ε) :
    ∃ (I : Type) (_ : Finite I) (a : I → E), ∀ f : Polar p, ‖f‖ ≤ 2 →
      (∀ i, ‖f (gaugeId p (a i))‖ ≤ ε) → ‖polarStep h f‖ ≤ 3*ε := by
  obtain ⟨I,i,a,t⟩ := d ε e
  refine ⟨I,i,a,fun f hf ha => ContinuousLinearMap.opNorm_le_of_unit_norm
    (by positivity) ?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := (gaugeId q).surjective y
  obtain ⟨j,hj⟩ := t x hy.le
  have w := (norm_control p f (x-a j)).trans
    (mul_le_mul hf hj (show 0 ≤ p (x-a j) from norm_nonneg (gaugeId p _)) (by norm_num))
  rw [map_sub,map_sub] at w
  rw [polarStep_apply]
  calc
    _ ≤ ‖f (gaugeId p x) - f (gaugeId p (a j))‖ + ‖f (gaugeId p (a j))‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ 2*ε + ε := add_le_add w (ha j)
    _ = _ := by ring

end ANNS.ChapterIII.SupportDuality
