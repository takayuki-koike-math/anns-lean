module

public import ANNS.ChapterI.GreeneResidual

/-! # Closed bounds for all the perturbations, including far from compact sets
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open Module

variable {H : Type*} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
variable {M : Type*} {k : ℕ} (u : M → H →ₗ[ℝ] ℝ) (S : Set H)

def Box (k : ℕ) : Set (Fin k → H) :=
  {p | ∀ i x b,(∀ h ∈ S,|u x h| ≤ b) → |u x (p i)| ≤ b}

omit [TopologicalSpace H] in
theorem zero_box (h₀ : 0 ∈ S) : (0 : Fin k → H) ∈ Box u S k :=
  fun _ _ _ hb ↦ hb 0 h₀

theorem closed_box (hu : ∀ x,Continuous (u x)) : IsClosed (Box u S k) := by
  unfold Box
  simp only [ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun x ↦ isClosed_iInter fun b ↦
    isClosed_iInter fun _ ↦ isClosed_le ((hu x).comp (continuous_apply i)).abs continuous_const

omit [TopologicalSpace H] in
theorem allowed_box {h : H} (hh : h ∈ S) : Allowed (Box u S k) h := by
  intro p hp t ht ht' b hb i x c hc
  have hbi := (norm_le_pi_norm b i).trans hb.le
  rw [Real.norm_eq_abs] at hbi
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  calc
    _ ≤ |(1-t)*u x (p i)| + |b i*u x h| := abs_add_le _ _
    _ ≤ (1-t)*c + t*c := by
      rw [abs_mul,abs_mul,abs_of_pos (sub_pos.mpr ht')]
      exact add_le_add (mul_le_mul_of_nonneg_left (hp i x c hc) (sub_nonneg.mpr ht'.le))
        (mul_le_mul hbi (hc h hh) (abs_nonneg _) ht.le)
    _ = c := by ring

end ANNS.GreeneWu
